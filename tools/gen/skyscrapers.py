"""Skyscrapers challenges: `python3 tools/gen/skyscrapers.py`.

A random Latin square is filled by randomized backtracking. Every clue around the grid is
derived from it; if the clues alone leave several solutions, given heights of the square are
added until the solution is unique. Then clues and given heights are removed in random order
while the solution stays unique: all the way for hard puzzles, down to a share of them for
easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def random_latin(n, rng):
    """A random Latin square on 1..n, as a list of rows."""
    g = [[0] * n for _ in range(n)]

    def fill(k):
        if k == n * n:
            return True
        r, c = divmod(k, n)
        vals = list(range(1, n + 1))
        rng.shuffle(vals)
        for v in vals:
            if all(g[r][j] != v for j in range(c)) and all(g[i][c] != v for i in range(r)):
                g[r][c] = v
                if fill(k + 1):
                    return True
        g[r][c] = 0
        return False

    assert fill(0)
    return g


def seen(line):
    top, k = 0, 0
    for h in line:
        if h > top:
            top, k = h, k + 1
    return k


def lines_of(n):
    """The lines seen from each clue: ('top', c), ('bottom', c), ('left', r), ('right', r),
    each as the list of cells from the clue inwards."""
    out = {}
    for i in range(n):
        out[("top", i)] = [(r, i) for r in range(n)]
        out[("bottom", i)] = [(r, i) for r in reversed(range(n))]
        out[("left", i)] = [(i, c) for c in range(n)]
        out[("right", i)] = [(i, c) for c in reversed(range(n))]
    return out


def model_of(n, givens, clues):
    model = cp_model.CpModel()
    x = {(r, c): model.NewIntVar(1, n, "") for r in range(n) for c in range(n)}
    for i in range(n):
        model.AddAllDifferent([x[(i, j)] for j in range(n)])
        model.AddAllDifferent([x[(j, i)] for j in range(n)])
    for k, v in givens.items():
        model.Add(x[k] == v)
    lines = lines_of(n)
    for key, m in clues.items():
        cells = lines[key]
        vis = [model.NewConstant(1)]
        top = x[cells[0]]
        for k in cells[1:]:
            v = model.NewBoolVar("")
            model.Add(x[k] > top).OnlyEnforceIf(v)
            model.Add(x[k] < top).OnlyEnforceIf(v.Not())
            nxt = model.NewIntVar(1, n, "")
            model.AddMaxEquality(nxt, [top, x[k]])
            top = nxt
            vis.append(v)
        model.Add(sum(vis) == m)
    return model, x


def solutions(n, givens, clues, limit=2):
    model, x = model_of(n, givens, clues)
    vs = list(x.values())
    sols = count_solutions(model, vs, limit)
    return [[[s[x[(r, c)]] for c in range(n)] for r in range(n)] for s in sols]


def other_solution(n, givens, clues, g):
    """A solution other than `g`, or None. One solver thread, so that the answer (and so the
    generated puzzles) do not depend on timing."""
    model, x = model_of(n, givens, clues)
    diff = []
    for (r, c), v in x.items():
        b = model.NewBoolVar("")
        model.Add(v != g[r][c]).OnlyEnforceIf(b)
        diff.append(b)
    model.AddBoolOr(diff)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 0
    st = solver.Solve(model)
    if st == cp_model.INFEASIBLE:
        return None
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return [[solver.Value(x[(r, c)]) for c in range(n)] for r in range(n)]


def make(n, difficulty, rng):
    g = random_latin(n, rng)
    clues = {key: seen([g[r][c] for r, c in cells]) for key, cells in lines_of(n).items()}
    givens = {}
    cells = [(r, c) for r in range(n) for c in range(n)]
    rng.shuffle(cells)
    while (other := other_solution(n, givens, clues, g)) is not None:
        # Give a cell where the other solution differs.
        k = next(k for k in cells if other[k[0]][k[1]] != g[k[0]][k[1]])
        givens[k] = g[k[0]][k[1]]
    keep = {"easy": 0.75, "normal": 0.5, "hard": 0.0}[difficulty]
    total = len(clues) + len(givens)
    items = [("c", k) for k in clues] + [("g", k) for k in givens]
    rng.shuffle(items)
    for kind, k in items:
        if len(clues) + len(givens) <= keep * total:
            break
        tc, tg = dict(clues), dict(givens)
        if kind == "c":
            del tc[k]
        else:
            del tg[k]
        if len(solutions(n, tg, tc)) == 1:
            clues, givens = tc, tg
    sols = solutions(n, givens, clues)
    assert len(sols) == 1 and sols[0] == g
    return g, givens, clues


def spec_lines(n, givens, clues):
    def clue(key):
        return str(clues[key]) if key in clues else " "

    out = ["  " + " ".join(clue(("top", c)) for c in range(n))]
    for r in range(n):
        cells = " ".join(str(givens[(r, c)]) if (r, c) in givens else "." for c in range(n))
        out.append(f"{clue(('left', r))} {cells} {clue(('right', r))}")
    out.append("  " + " ".join(clue(("bottom", c)) for c in range(n)))
    return [l.rstrip() for l in out]


def answer_lines(g):
    return [" ".join(map(str, row)) for row in g]


PLAN = [(4, "easy"), (4, "normal"), (5, "easy"), (5, "normal"), (5, "hard"), (6, "normal"),
        (6, "hard"), (7, "normal"), (7, "hard"), (7, "hard")]


def plural(k, word):
    return f"{k} {word}" + ("" if k == 1 else "s")


def main():
    rng = random.Random(2028)
    puzzles = []
    for n, d in PLAN:
        g, givens, clues = make(n, d, rng)
        puzzles.append(Puzzle(n, n, d, spec_lines(n, givens, clues), answer_lines(g),
                              note=f"{plural(len(clues), 'clue')} and {plural(len(givens), 'given height')}."))
        print(n, d, len(clues), len(givens), flush=True)
    write_game(Game("Skyscrapers", "Skyscrapers", "SK", "tools/gen/skyscrapers.py",
                    "Skyscrapers.grid", spec_type=lambda p: f"Skyscrapers.Spec {p.rows}"),
               puzzles)


if __name__ == "__main__":
    main()
