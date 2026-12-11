"""Tents challenges: `python3 tools/gen/tents.py`.

Tents are put one at a time on random cells that touch no tent yet (not even diagonally), each
with a tree on a random free side neighbour, until about a fifth of the grid has tents or no
tent fits. The rows and columns get their tent counts. The layout is kept only if the tents
*and their pairing with the trees* are the only solution (the solver's unknowns are the tents
with their directions, so a second pairing of the same tents counts as a second solution). For
the harder puzzles, row and column numbers are then removed in random order while the solution
stays unique: all the way for hard puzzles, down to a share of them for normal ones; easy
puzzles keep them all.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

# Directions of a tent's tree, numbered as in `Tents.Tent`: 1 up, 2 down, 3 left, 4 right.
DIRS = {1: (-1, 0), 2: (1, 0), 3: (0, -1), 4: (0, 1)}
CHAR = {1: "^", 2: "v", 3: "<", 4: ">"}


def build(n, m, trees, rowc, colc):
    model = cp_model.CpModel()
    d = {}  # (r, c, dir) -> bool: a tent in (r, c) tied to the tree in direction dir
    for r in range(n):
        for c in range(m):
            if (r, c) in trees:
                continue
            for k, (dr, dc) in DIRS.items():
                if (r + dr, c + dc) in trees:
                    d[r, c, k] = model.NewBoolVar(f"d{r},{c},{k}")
    tent = {}
    for r in range(n):
        for c in range(m):
            vs = [d[r, c, k] for k in DIRS if (r, c, k) in d]
            tent[r, c] = vs
            if len(vs) > 1:
                model.Add(sum(vs) <= 1)
    for (r, c) in trees:
        model.Add(sum(d[r - dr, c - dc, k] for k, (dr, dc) in DIRS.items()
                      if (r - dr, c - dc, k) in d) == 1)
    for r in range(n - 1):
        for c in range(m - 1):
            vs = [v for k in [(r, c), (r + 1, c), (r, c + 1), (r + 1, c + 1)] for v in tent[k]]
            if len(vs) > 1:
                model.Add(sum(vs) <= 1)
    for r, v in rowc.items():
        model.Add(sum(x for c in range(m) for x in tent[r, c]) == v)
    for c, v in colc.items():
        model.Add(sum(x for r in range(n) for x in tent[r, c]) == v)
    return model, d


def unique(n, m, trees, rowc, colc, sol):
    model, d = build(n, m, trees, rowc, colc)
    model.AddBoolOr([d[k].Not() if k in sol else d[k] for k in d])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return st == cp_model.INFEASIBLE


def layout(n, m, rng):
    cells = [(r, c) for r in range(n) for c in range(m)]
    rng.shuffle(cells)
    tents, trees, sol = set(), set(), set()
    target = round(n * m / 5)
    for (r, c) in cells:
        if len(tents) >= target:
            break
        if (r, c) in trees:
            continue
        if any((r + dr, c + dc) in tents for dr in (-1, 0, 1) for dc in (-1, 0, 1)):
            continue
        ks = [k for k, (dr, dc) in DIRS.items()
              if 0 <= r + dr < n and 0 <= c + dc < m
              and (r + dr, c + dc) not in trees and (r + dr, c + dc) not in tents]
        if not ks:
            continue
        k = rng.choice(ks)
        tents.add((r, c))
        trees.add((r + DIRS[k][0], c + DIRS[k][1]))
        sol.add((r, c, k))
    return trees, sol


def make(n, m, difficulty, rng):
    tries = 0
    while True:
        tries += 1
        trees, sol = layout(n, m, rng)
        rowc = {r: sum(1 for (a, _, _) in sol if a == r) for r in range(n)}
        colc = {c: sum(1 for (_, b, _) in sol if b == c) for c in range(m)}
        if unique(n, m, trees, rowc, colc, sol):
            break
    keep = {"easy": 1.0, "normal": 0.75, "hard": 0.0}[difficulty]
    total = n + m
    order = [("r", r) for r in range(n)] + [("c", c) for c in range(m)]
    rng.shuffle(order)
    for kind, i in order:
        if len(rowc) + len(colc) <= keep * total:
            break
        tr, tc = dict(rowc), dict(colc)
        del (tr if kind == "r" else tc)[i]
        if unique(n, m, trees, tr, tc, sol):
            rowc, colc = tr, tc
    model, d = build(n, m, trees, rowc, colc)
    sols = count_solutions(model, list(d.values()), 2)
    assert len(sols) == 1 and {k for k in d if sols[0][d[k]]} == sol
    return trees, sol, rowc, colc, tries


def num(v):
    return "." if v is None else "0123456789abcdefghijklmnopqrstuvwxyz"[v]


def lines(n, m, trees, rowc, colc, sol=None):
    arrow = {(r, c): CHAR[k] for (r, c, k) in sol} if sol else {}
    out = []
    for r in range(n):
        cells = ["T" if (r, c) in trees else arrow.get((r, c), ".") for c in range(m)]
        out.append(" ".join(cells + [num(rowc.get(r))]))
    out.append(" ".join(num(colc.get(c)) for c in range(m)))
    return out


PLAN = [(6, 6, "easy"), (6, 6, "normal"), (8, 8, "easy"), (8, 8, "normal"), (8, 8, "hard"),
        (10, 10, "normal"), (10, 10, "hard"), (12, 12, "normal"), (12, 12, "hard"),
        (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        trees, sol, rowc, colc, tries = make(n, m, d, rng)
        given = len(rowc) + len(colc)
        puzzles.append(Puzzle(n, m, d, lines(n, m, trees, rowc, colc),
                              lines(n, m, trees, rowc, colc, sol),
                              note=f"{len(trees)} trees; {given} of the {n + m} row and "
                                   f"column numbers are given."))
        print(n, m, d, len(trees), given, "tries", tries, flush=True)
    write_game(Game("Tents", "Tents", "TE", "tools/gen/tents.py", "Tents.tents"), puzzles)


if __name__ == "__main__":
    main()
