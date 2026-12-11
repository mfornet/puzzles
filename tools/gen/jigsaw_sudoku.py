"""Jigsaw Sudoku challenges: `python3 tools/gen/jigsaw_sudoku.py`.

The regions start as the rows of the grid and are reshaped by many random swaps of two cells
on the border between two regions, kept when both regions stay connected. A random full
solution is then found by the solver (one thread, so that it does not depend on timing; the
first row is fixed to a random order of the numbers). Given numbers are removed in random order
while the solution stays unique: all the way for hard puzzles, down to a share of the cells for
easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def nbrs(n, r, c):
    for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        if 0 <= r + dr < n and 0 <= c + dc < n:
            yield r + dr, c + dc


def connected(n, reg, g):
    cells = [(r, c) for r in range(n) for c in range(n) if reg[r][c] == g]
    seen = {cells[0]}
    todo = [cells[0]]
    while todo:
        r, c = todo.pop()
        for k in nbrs(n, r, c):
            if k not in seen and reg[k[0]][k[1]] == g:
                seen.add(k)
                todo.append(k)
    return len(seen) == len(cells)


def random_regions(n, rng, steps):
    """`n` connected regions of `n` cells, numbered 0..n-1, as a list of rows."""
    reg = [[r] * n for r in range(n)]
    cells = [(r, c) for r in range(n) for c in range(n)]
    done = 0
    while done < steps:
        a = rng.choice(cells)
        ga = reg[a[0]][a[1]]
        # Swap a with a cell b of a neighbouring region gb that lies next to a's region.
        others = [k for k in nbrs(n, *a) if reg[k[0]][k[1]] != ga]
        if not others:
            continue
        o = rng.choice(others)
        gb = reg[o[0]][o[1]]
        cand = [k for k in cells if reg[k[0]][k[1]] == gb and k != a
                and any(reg[x][y] == ga for x, y in nbrs(n, *k))]
        if not cand:
            continue
        b = rng.choice(cand)
        reg[a[0]][a[1]], reg[b[0]][b[1]] = gb, ga
        if connected(n, reg, ga) and connected(n, reg, gb):
            done += 1
        else:
            reg[a[0]][a[1]], reg[b[0]][b[1]] = ga, gb
    return reg


def model_of(n, reg, givens):
    model = cp_model.CpModel()
    x = {(r, c): model.NewIntVar(1, n, f"x{r}_{c}") for r in range(n) for c in range(n)}
    for i in range(n):
        model.AddAllDifferent([x[(i, j)] for j in range(n)])
        model.AddAllDifferent([x[(j, i)] for j in range(n)])
        model.AddAllDifferent([x[(r, c)] for r in range(n) for c in range(n) if reg[r][c] == i])
    for k, v in givens.items():
        model.Add(x[k] == v)
    return model, x


def full_solution(n, reg, rng):
    """A solution with no givens (one solver thread), or None if there is none."""
    first = list(range(1, n + 1))
    rng.shuffle(first)
    model, x = model_of(n, reg, {(0, c): first[c] for c in range(n)})
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = rng.randrange(1000)
    solver.parameters.max_time_in_seconds = 20
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return [[solver.Value(x[(r, c)]) for c in range(n)] for r in range(n)]


def unique(n, reg, givens):
    model, x = model_of(n, reg, givens)
    return len(count_solutions(model, list(x.values()), 2)) == 1


def make(n, difficulty, rng):
    while True:
        reg = random_regions(n, rng, 60 * n)
        g = full_solution(n, reg, rng)
        if g is not None:
            break
    givens = {(r, c): g[r][c] for r in range(n) for c in range(n)}
    keep = {"easy": 0.5, "normal": 0.36, "hard": 0.0}[difficulty]
    cells = list(givens)
    rng.shuffle(cells)
    for k in cells:
        if len(givens) <= keep * n * n:
            break
        t = dict(givens)
        del t[k]
        if unique(n, reg, t):
            givens = t
    model, x = model_of(n, reg, givens)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and all(sols[0][x[(r, c)]] == g[r][c] for r in range(n) for c in range(n))
    return reg, g, givens


def spec_lines(n, reg, givens):
    out = []
    for r in range(n):
        nums = " ".join(str(givens[(r, c)]) if (r, c) in givens else "." for c in range(n))
        regs = " ".join(chr(ord("a") + reg[r][c]) for c in range(n))
        out.append(nums + "   " + regs)
    return out


def answer_lines(g):
    return [" ".join(map(str, row)) for row in g]


PLAN = [(6, "easy"), (6, "normal"), (7, "easy"), (7, "normal"), (8, "normal"), (8, "hard"),
        (9, "easy"), (9, "normal"), (9, "hard"), (9, "hard")]


def plural(k, word):
    return f"{k} {word}" + ("" if k == 1 else "s")


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, d in PLAN:
        reg, g, givens = make(n, d, rng)
        puzzles.append(Puzzle(n, n, d, spec_lines(n, reg, givens), answer_lines(g),
                              note=f"{plural(len(givens), 'given number')}."))
        print(n, d, len(givens), flush=True)
    write_game(Game("JigsawSudoku", "Jigsaw Sudoku", "JS", "tools/gen/jigsaw_sudoku.py",
                    "JigsawSudoku.grid", spec_type=lambda p: f"JigsawSudoku.Spec {p.rows}"),
               puzzles)


if __name__ == "__main__":
    main()
