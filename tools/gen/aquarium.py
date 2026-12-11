"""Aquarium challenges: `python3 tools/gen/aquarium.py`.

The grid is cut into aquariums: from random free cells, regions grown at random through free
side neighbours up to a random size 2–`maxsize`; a cell left alone is joined to a neighbouring
aquarium. Each aquarium gets a random water level (one of its rows, or empty: every cell of it
in that row or lower is filled), and the rows and columns their counts. The layout is kept only
if this makes the water the only solution. Then, for the harder puzzles, row and column numbers
are removed in random order while the solution stays unique: all the way for hard puzzles, down
to a share of them for normal ones; easy puzzles keep them all.
"""

import random
import string
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]
NAMES = string.ascii_lowercase + string.ascii_uppercase


def regions(n, m, maxsize, rng):
    """A list of regions (lists of cells) covering the grid."""
    owner = {}
    regs = []
    cells = [(r, c) for r in range(n) for c in range(m)]
    rng.shuffle(cells)
    for start in cells:
        if start in owner:
            continue
        target = rng.randint(2, maxsize)
        reg = [start]
        owner[start] = len(regs)
        while len(reg) < target:
            front = sorted({(r + dr, c + dc) for (r, c) in reg for dr, dc in DIRS
                            if 0 <= r + dr < n and 0 <= c + dc < m
                            and (r + dr, c + dc) not in owner})
            if not front:
                break
            k = rng.choice(front)
            reg.append(k)
            owner[k] = len(regs)
        regs.append(reg)
    for i, reg in enumerate(regs):
        if len(reg) != 1:
            continue
        (r, c) = reg[0]
        opts = sorted({owner[r + dr, c + dc] for dr, dc in DIRS
                       if (r + dr, c + dc) in owner and owner[r + dr, c + dc] != i})
        j = rng.choice(opts)
        regs[j].append((r, c))
        owner[r, c] = j
        regs[i] = []
    return [g for g in regs if g]


def build(n, m, regs, rowc, colc):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"x{r},{c}") for r in range(n) for c in range(m)}
    for reg in regs:
        levels = sorted({r for r, _ in reg})
        for lv in levels:
            row = [k for k in reg if k[0] == lv]
            for k in row[1:]:
                model.Add(x[k] == x[row[0]])
        for a, b in zip(levels, levels[1:]):
            ka = next(k for k in reg if k[0] == a)
            kb = next(k for k in reg if k[0] == b)
            model.AddImplication(x[ka], x[kb])
    for r, v in rowc.items():
        model.Add(sum(x[r, c] for c in range(m)) == v)
    for c, v in colc.items():
        model.Add(sum(x[r, c] for r in range(n)) == v)
    return model, x


def unique(n, m, regs, rowc, colc, W):
    model, x = build(n, m, regs, rowc, colc)
    model.AddBoolOr([x[k].Not() if k in W else x[k] for k in x])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return st == cp_model.INFEASIBLE


def make(n, m, maxsize, difficulty, rng):
    tries = 0
    while True:
        tries += 1
        regs = regions(n, m, maxsize, rng)
        if len(regs) > len(NAMES):
            continue
        W = set()
        for reg in regs:
            levels = sorted({r for r, _ in reg}) + [n]
            t = rng.choice(levels)
            W.update(k for k in reg if k[0] >= t)
        rowc = {r: sum((r, c) in W for c in range(m)) for r in range(n)}
        colc = {c: sum((r, c) in W for r in range(n)) for c in range(m)}
        if unique(n, m, regs, rowc, colc, W):
            break
    keep = {"easy": 1.0, "normal": 0.8, "hard": 0.0}[difficulty]
    order = [("r", r) for r in range(n)] + [("c", c) for c in range(m)]
    rng.shuffle(order)
    for kind, i in order:
        if len(rowc) + len(colc) <= keep * (n + m):
            break
        tr, tc = dict(rowc), dict(colc)
        del (tr if kind == "r" else tc)[i]
        if unique(n, m, regs, tr, tc, W):
            rowc, colc = tr, tc
    model, x = build(n, m, regs, rowc, colc)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and {k for k in x if sols[0][x[k]]} == W
    return regs, W, rowc, colc, tries


def num(v):
    return "." if v is None else "0123456789abcdefghijklmnopqrstuvwxyz"[v]


def lines(n, m, rowc, colc, cell):
    out = [" ".join([cell(r, c) for c in range(m)] + [num(rowc.get(r))]) for r in range(n)]
    out.append(" ".join(num(colc.get(c)) for c in range(m)))
    return out


PLAN = [(6, 6, 5, "easy"), (6, 6, 5, "normal"), (6, 6, 6, "hard"), (8, 8, 6, "easy"),
        (8, 8, 6, "normal"), (8, 8, 7, "hard"), (10, 10, 7, "normal"), (10, 10, 8, "hard"),
        (12, 12, 8, "normal"), (12, 12, 9, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, maxsize, d in PLAN:
        regs, W, rowc, colc, tries = make(n, m, maxsize, d, rng)
        # Name the aquariums in reading order of their first cell.
        firsts = sorted((min(reg), i) for i, reg in enumerate(regs))
        name = {}
        for j, (_, i) in enumerate(firsts):
            for k in regs[i]:
                name[k] = NAMES[j]
        given = len(rowc) + len(colc)
        puzzles.append(Puzzle(n, m, d, lines(n, m, rowc, colc, lambda r, c: name[r, c]),
                              lines(n, m, rowc, colc,
                                    lambda r, c: "#" if (r, c) in W else "."),
                              note=f"{len(regs)} aquariums; {given} of the {n + m} row and "
                                   f"column numbers are given."))
        print(n, m, d, len(regs), given, "tries", tries, flush=True)
    write_game(Game("Aquarium", "Aquarium", "AQ", "tools/gen/aquarium.py", "Aquarium.water"),
               puzzles)


if __name__ == "__main__":
    main()
