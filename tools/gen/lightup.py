"""Light Up challenges: `python3 tools/gen/lightup.py`.

A random layout of black cells (15–25% of the grid), then bulbs put one at a time on random
unlit white cells until every white cell is lit. Every black cell gets the number of bulbs
next to it; the layout is kept only if this makes the bulbs the only solution. The numbers are
then removed in random order (their cells stay black) while the solution stays unique: all
the way for hard puzzles, down to a share of the black cells for easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def sides(n, m, r, c):
    return [(r + dr, c + dc) for dr, dc in DIRS if 0 <= r + dr < n and 0 <= c + dc < m]


def ray(n, m, B, r, c, dr, dc):
    out = []
    r, c = r + dr, c + dc
    while 0 <= r < n and 0 <= c < m and (r, c) not in B:
        out.append((r, c))
        r, c = r + dr, c + dc
    return out


def seen(n, m, B, r, c):
    """The white cells a bulb in (r, c) lights, (r, c) included."""
    return [(r, c)] + [k for dr, dc in DIRS for k in ray(n, m, B, r, c, dr, dc)]


def segments(n, m, B):
    """The maximal runs of white cells in the rows and the columns."""
    segs = []
    for r in range(n):
        for c in range(m):
            if (r, c) in B:
                continue
            if c == 0 or (r, c - 1) in B:
                segs.append([(r, c)] + ray(n, m, B, r, c, 0, 1))
            if r == 0 or (r - 1, c) in B:
                segs.append([(r, c)] + ray(n, m, B, r, c, 1, 0))
    return segs


def build(n, m, B, clues):
    model = cp_model.CpModel()
    white = [(r, c) for r in range(n) for c in range(m) if (r, c) not in B]
    x = {k: model.NewBoolVar(str(k)) for k in white}
    for k in white:
        model.AddBoolOr([x[k2] for k2 in seen(n, m, B, *k)])
    for seg in segments(n, m, B):
        model.Add(sum(x[k] for k in seg) <= 1)
    for (r, c), v in clues.items():
        model.Add(sum(x[k] for k in sides(n, m, r, c) if k in x) == v)
    return model, x


def unique(n, m, B, clues, L):
    model, x = build(n, m, B, clues)
    model.AddBoolOr([x[k].Not() if k in L else x[k] for k in x])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return st == cp_model.INFEASIBLE


def make(n, m, difficulty, rng):
    tries = 0
    while True:
        tries += 1
        density = rng.uniform(0.15, 0.25)
        B = set(rng.sample([(r, c) for r in range(n) for c in range(m)], round(density * n * m)))
        white = [(r, c) for r in range(n) for c in range(m) if (r, c) not in B]
        rng.shuffle(white)
        L, lit = set(), set()
        for k in white:
            if k not in lit:
                L.add(k)
                lit.update(seen(n, m, B, *k))
        clues = {k: sum(k2 in L for k2 in sides(n, m, *k)) for k in B}
        if unique(n, m, B, clues, L):
            break
    keep = {"easy": 0.7, "normal": 0.45, "hard": 0.0}[difficulty]
    order = sorted(clues)
    rng.shuffle(order)
    for k in order:
        if len(clues) <= keep * len(B):
            break
        trial = dict(clues)
        del trial[k]
        if unique(n, m, B, trial, L):
            clues = trial
    model, x = build(n, m, B, clues)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and {k for k in x if sols[0][x[k]]} == L
    return B, L, clues, tries


def cell(B, clues, k, bulbs=None):
    if k in clues:
        return str(clues[k])
    if k in B:
        return "#"
    return "*" if bulbs and k in bulbs else "."


def spec_lines(n, m, B, clues):
    return [" ".join(cell(B, clues, (r, c)) for c in range(m)) for r in range(n)]


def answer_lines(n, m, B, clues, L):
    return [" ".join(cell(B, clues, (r, c), L) for c in range(m)) for r in range(n)]


PLAN = [(7, 7, "easy"), (7, 7, "normal"), (7, 7, "hard"), (10, 10, "easy"), (10, 10, "normal"),
        (10, 10, "hard"), (10, 10, "hard"), (14, 14, "normal"), (14, 14, "hard"),
        (14, 14, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        B, L, clues, tries = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, B, clues),
                              answer_lines(n, m, B, clues, L),
                              note=f"{len(B)} black cells, {len(clues)} of them numbered."))
        print(n, m, d, len(B), len(clues), len(L), "tries", tries, flush=True)
    write_game(Game("LightUp", "Light Up", "LU", "tools/gen/lightup.py", "LightUp.bulbs"),
               puzzles)


if __name__ == "__main__":
    main()
