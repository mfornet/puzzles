"""Futoshiki challenges: `python3 tools/gen/futoshiki.py`.

A random Latin square is filled by randomized backtracking. Every inequality sign between side
neighbours is derived from it; if the signs alone leave several solutions, given numbers of the
square are added until the solution is unique. Then signs and given numbers are removed in
random order while the solution stays unique: all the way for hard puzzles, down to a share of
them for easier ones.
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


def all_signs(n, g):
    """Every sign: ('h', r, c) between (r, c) and (r, c+1), ('v', r, c) between (r, c) and
    (r+1, c), with value True when the first cell is the smaller."""
    s = {}
    for r in range(n):
        for c in range(n):
            if c + 1 < n:
                s[("h", r, c)] = g[r][c] < g[r][c + 1]
            if r + 1 < n:
                s[("v", r, c)] = g[r][c] < g[r + 1][c]
    return s


def model_of(n, givens, signs):
    model = cp_model.CpModel()
    x = {(r, c): model.NewIntVar(1, n, f"x{r}{c}") for r in range(n) for c in range(n)}
    for i in range(n):
        model.AddAllDifferent([x[(i, j)] for j in range(n)])
        model.AddAllDifferent([x[(j, i)] for j in range(n)])
    for k, v in givens.items():
        model.Add(x[k] == v)
    for (d, r, c), lt in signs.items():
        a = x[(r, c)]
        b = x[(r, c + 1)] if d == "h" else x[(r + 1, c)]
        model.Add(a < b) if lt else model.Add(a > b)
    return model, x


def solutions(n, givens, signs, limit=2):
    model, x = model_of(n, givens, signs)
    vs = list(x.values())
    sols = count_solutions(model, vs, limit)
    return [[[s[x[(r, c)]] for c in range(n)] for r in range(n)] for s in sols]


def other_solution(n, givens, signs, g):
    """A solution other than `g`, or None. One solver thread, so that the answer (and so the
    generated puzzles) do not depend on timing."""
    model, x = model_of(n, givens, signs)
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
    signs = all_signs(n, g)
    givens = {}
    cells = [(r, c) for r in range(n) for c in range(n)]
    rng.shuffle(cells)
    while (other := other_solution(n, givens, signs, g)) is not None:
        # Give a cell where the other solution differs.
        k = next(k for k in cells if other[k[0]][k[1]] != g[k[0]][k[1]])
        givens[k] = g[k[0]][k[1]]
    keep = {"easy": 0.6, "normal": 0.35, "hard": 0.0}[difficulty]
    total = len(signs) + len(givens)
    items = [("s", k) for k in signs] + [("g", k) for k in givens]
    rng.shuffle(items)
    for kind, k in items:
        if len(signs) + len(givens) <= keep * total:
            break
        ts, tg = dict(signs), dict(givens)
        if kind == "s":
            del ts[k]
        else:
            del tg[k]
        if len(solutions(n, tg, ts)) == 1:
            signs, givens = ts, tg
    sols = solutions(n, givens, signs)
    assert len(sols) == 1 and sols[0] == g
    return g, givens, signs


def spec_lines(n, givens, signs):
    out = []
    for r in range(n):
        line = []
        for c in range(n):
            line.append(str(givens[(r, c)]) if (r, c) in givens else ".")
            if c + 1 < n:
                s = signs.get(("h", r, c))
                line.append(" " if s is None else "<" if s else ">")
        out.append("".join(line))
        if r + 1 < n:
            line = []
            for c in range(n):
                s = signs.get(("v", r, c))
                line.append(" " if s is None else "^" if s else "v")
                if c + 1 < n:
                    line.append(" ")
            out.append("".join(line).rstrip())
    return out


def answer_lines(g):
    return [" ".join(map(str, row)) for row in g]


PLAN = [(4, "easy"), (5, "easy"), (5, "normal"), (6, "normal"), (6, "hard"), (7, "normal"),
        (7, "hard"), (8, "hard"), (9, "normal"), (9, "hard")]


def plural(k, word):
    return f"{k} {word}" + ("" if k == 1 else "s")


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, d in PLAN:
        g, givens, signs = make(n, d, rng)
        puzzles.append(Puzzle(n, n, d, spec_lines(n, givens, signs), answer_lines(g),
                              note=f"{plural(len(givens), 'given number')} and {plural(len(signs), 'sign')}."))
        print(n, d, len(givens), len(signs), flush=True)
    write_game(Game("Futoshiki", "Futoshiki", "FU", "tools/gen/futoshiki.py", "Futoshiki.grid",
                    spec_type=lambda p: f"Futoshiki.Spec {p.rows}"), puzzles)


if __name__ == "__main__":
    main()
