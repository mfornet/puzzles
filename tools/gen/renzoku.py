"""Renzoku challenges: `python3 tools/gen/renzoku.py`.

A random Latin square is filled by randomized backtracking. The dots are derived from it: one
between every two side neighbours holding consecutive numbers, and none elsewhere (they all
stay, since a missing dot is a clue too). All the numbers start given; they are then removed in
random order while the solution stays unique: all the way for hard puzzles, down to a share of
the cells for easier ones.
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


def all_dots(n, g):
    """For every pair of side neighbours, whether they are consecutive: ('h', r, c) is the pair
    (r, c), (r, c+1); ('v', r, c) the pair (r, c), (r+1, c)."""
    d = {}
    for r in range(n):
        for c in range(n):
            if c + 1 < n:
                d[("h", r, c)] = abs(g[r][c] - g[r][c + 1]) == 1
            if r + 1 < n:
                d[("v", r, c)] = abs(g[r][c] - g[r + 1][c]) == 1
    return d


def solutions(n, givens, dots, limit=2):
    model = cp_model.CpModel()
    # One-hot: b[r, c, v] says cell (r, c) holds v.
    b = {(r, c, v): model.NewBoolVar("") for r in range(n) for c in range(n)
         for v in range(1, n + 1)}
    for i in range(n):
        for j in range(n):
            model.AddExactlyOne(b[(i, j, v)] for v in range(1, n + 1))
        for v in range(1, n + 1):
            model.AddExactlyOne(b[(i, j, v)] for j in range(n))
            model.AddExactlyOne(b[(j, i, v)] for j in range(n))
    for (r, c), v in givens.items():
        model.Add(b[(r, c, v)] == 1)
    for (d, r, c), dot in dots.items():
        r2, c2 = (r, c + 1) if d == "h" else (r + 1, c)
        for v in range(1, n + 1):
            near = [b[(r2, c2, w)] for w in (v - 1, v + 1) if 1 <= w <= n]
            if dot:
                # v here needs v ± 1 there.
                model.AddBoolOr(near + [b[(r, c, v)].Not()])
            else:
                for w in near:
                    model.AddBoolOr([b[(r, c, v)].Not(), w.Not()])
    vs = list(b.values())
    sols = count_solutions(model, vs, limit)
    return [[[next(v for v in range(1, n + 1) if s[b[(r, c, v)]]) for c in range(n)]
             for r in range(n)] for s in sols]


def make(n, difficulty, rng):
    g = random_latin(n, rng)
    dots = all_dots(n, g)
    givens = {(r, c): g[r][c] for r in range(n) for c in range(n)}
    keep = {"easy": 0.3, "normal": 0.15, "hard": 0.0}[difficulty]
    order = list(givens)
    rng.shuffle(order)
    for k in order:
        if len(givens) <= keep * n * n:
            break
        trial = dict(givens)
        del trial[k]
        if len(solutions(n, trial, dots)) == 1:
            givens = trial
    sols = solutions(n, givens, dots)
    assert len(sols) == 1 and sols[0] == g
    return g, givens, dots


def spec_lines(n, givens, dots):
    out = []
    for r in range(n):
        line = []
        for c in range(n):
            line.append(str(givens[(r, c)]) if (r, c) in givens else ".")
            if c + 1 < n:
                line.append("o" if dots[("h", r, c)] else " ")
        out.append("".join(line))
        if r + 1 < n:
            out.append(" ".join("o" if dots[("v", r, c)] else " " for c in range(n)).rstrip())
    return out


def answer_lines(g):
    return [" ".join(map(str, row)) for row in g]


PLAN = [(4, "easy"), (5, "easy"), (5, "normal"), (6, "normal"), (6, "hard"), (7, "normal"),
        (7, "hard"), (8, "hard"), (9, "normal"), (9, "hard")]


def plural(k, word):
    return f"{k} {word}" + ("" if k == 1 else "s")


def main():
    rng = random.Random(2027)
    puzzles = []
    for n, d in PLAN:
        g, givens, dots = make(n, d, rng)
        ndots = sum(dots.values())
        puzzles.append(Puzzle(n, n, d, spec_lines(n, givens, dots), answer_lines(g),
                              note=f"{plural(len(givens), 'given number')} and {plural(ndots, 'dot')}."))
        print(n, d, len(givens), ndots, flush=True)
    write_game(Game("Renzoku", "Renzoku", "RZ", "tools/gen/renzoku.py", "Renzoku.grid",
                    spec_type=lambda p: f"Renzoku.Spec {p.rows}"), puzzles)


if __name__ == "__main__":
    main()
