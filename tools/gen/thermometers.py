"""Thermometers challenges: `python3 tools/gen/thermometers.py`.

The grid is cut into thermometers: from random free cells, random walks through free cells (going
straight on with some probability, so there are straight and bent ones) of a random length
2–`maxlen`; a cell left alone is joined to a neighbouring thermometer whose bulb or end is next
to it (or the cutting starts again). Each thermometer gets a random level of mercury, and the
rows and columns their counts. The layout is kept only if this makes the mercury the only
solution. Then, for the harder puzzles, row and column numbers are removed in random order
while the solution stays unique: all the way for hard puzzles, down to a share of them for
normal ones; easy puzzles keep them all.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def cut(n, m, maxlen, rng):
    """Paths covering the grid, each a list of cells from bulb to end, or None."""
    owner = {}
    paths = []
    cells = [(r, c) for r in range(n) for c in range(m)]
    rng.shuffle(cells)
    for start in cells:
        if start in owner:
            continue
        target = rng.randint(2, maxlen)
        path = [start]
        owner[start] = len(paths)
        d = rng.choice(DIRS)
        while len(path) < target:
            r, c = path[-1]
            free = [(dr, dc) for dr, dc in DIRS
                    if 0 <= r + dr < n and 0 <= c + dc < m and (r + dr, c + dc) not in owner]
            if not free:
                break
            if d not in free or rng.random() < 0.35:
                d = rng.choice(free)
            k = (r + d[0], c + d[1])
            path.append(k)
            owner[k] = len(paths)
        paths.append(path)
    # Join the single cells to a neighbour's bulb or end.
    for i, path in enumerate(paths):
        if len(path) != 1:
            continue
        (r, c) = path[0]
        opts = []
        for dr, dc in DIRS:
            k = (r + dr, c + dc)
            if k not in owner or owner[k] == i:
                continue
            q = paths[owner[k]]
            if len(q) < 2 or len(q) >= maxlen:
                continue
            if q[-1] == k:
                opts.append((owner[k], "end"))
            elif q[0] == k:
                opts.append((owner[k], "bulb"))
        if not opts:
            return None
        j, where = rng.choice(opts)
        if where == "end":
            paths[j].append((r, c))
        else:
            paths[j].insert(0, (r, c))
        owner[r, c] = j
        paths[i] = []
    return [p for p in paths if p]


def build(n, m, paths, rowc, colc):
    model = cp_model.CpModel()
    x = {}
    for p in paths:
        prev = None
        for k in p:
            x[k] = model.NewBoolVar(f"x{k}")
            if prev is not None:
                model.AddImplication(x[k], x[prev])
            prev = k
    for r, v in rowc.items():
        model.Add(sum(x[r, c] for c in range(m)) == v)
    for c, v in colc.items():
        model.Add(sum(x[r, c] for r in range(n)) == v)
    return model, x


def unique(n, m, paths, rowc, colc, F):
    model, x = build(n, m, paths, rowc, colc)
    model.AddBoolOr([x[k].Not() if k in F else x[k] for k in x])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return st == cp_model.INFEASIBLE


def make(n, m, maxlen, difficulty, rng):
    tries = 0
    while True:
        tries += 1
        paths = cut(n, m, maxlen, rng)
        if paths is None:
            continue
        F = set()
        for p in paths:
            F.update(p[:rng.randint(0, len(p))])
        rowc = {r: sum((r, c) in F for c in range(m)) for r in range(n)}
        colc = {c: sum((r, c) in F for r in range(n)) for c in range(m)}
        if unique(n, m, paths, rowc, colc, F):
            break
    keep = {"easy": 1.0, "normal": 0.8, "hard": 0.0}[difficulty]
    order = [("r", r) for r in range(n)] + [("c", c) for c in range(m)]
    rng.shuffle(order)
    for kind, i in order:
        if len(rowc) + len(colc) <= keep * (n + m):
            break
        tr, tc = dict(rowc), dict(colc)
        del (tr if kind == "r" else tc)[i]
        if unique(n, m, paths, tr, tc, F):
            rowc, colc = tr, tc
    model, x = build(n, m, paths, rowc, colc)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and {k for k in x if sols[0][x[k]]} == F
    return paths, F, rowc, colc, tries


def num(v):
    return "." if v is None else "0123456789abcdefghijklmnopqrstuvwxyz"[v]


def arrows(paths):
    ch = {}
    for p in paths:
        ch[p[0]] = "o"
        for (a, b), (r, c) in zip(p, p[1:]):
            ch[r, c] = {(0, 1): ">", (0, -1): "<", (1, 0): "v", (-1, 0): "^"}[(r - a, c - b)]
    return ch


def lines(n, m, rowc, colc, cell):
    out = [" ".join([cell(r, c) for c in range(m)] + [num(rowc.get(r))]) for r in range(n)]
    out.append(" ".join(num(colc.get(c)) for c in range(m)))
    return out


PLAN = [(4, 4, 4, "easy"), (4, 4, 4, "normal"), (6, 6, 5, "easy"), (6, 6, 5, "normal"),
        (6, 6, 5, "hard"), (8, 8, 6, "normal"), (8, 8, 6, "hard"), (10, 10, 6, "normal"),
        (10, 10, 6, "hard"), (10, 10, 7, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, maxlen, d in PLAN:
        paths, F, rowc, colc, tries = make(n, m, maxlen, d, rng)
        ch = arrows(paths)
        given = len(rowc) + len(colc)
        bent = sum(1 for p in paths if len({r for r, _ in p}) > 1 and len({c for _, c in p}) > 1)
        puzzles.append(Puzzle(n, m, d, lines(n, m, rowc, colc, lambda r, c: ch[r, c]),
                              lines(n, m, rowc, colc,
                                    lambda r, c: "#" if (r, c) in F else "."),
                              note=f"{len(paths)} thermometers ({bent} bent); {given} of the "
                                   f"{n + m} row and column numbers are given."))
        print(n, m, d, len(paths), bent, given, "tries", tries, flush=True)
    write_game(Game("Thermometers", "Thermometers", "TH", "tools/gen/thermometers.py",
                    "Thermometers.mercury"), puzzles)


if __name__ == "__main__":
    main()
