"""Binairo (classic) challenges: `python3 tools/gen/binairo_classic.py`.

A full grid is built row by row from the valid rows (balanced, no three alike), at random,
backtracking on the columns (no three alike, never more than half of one colour, rows all
different), and kept when its columns are all different too. The given cells are then removed
in random order while the solution stays unique: all the way for hard puzzles, down to a
share of the cells for easier ones.
"""

import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def valid_lines(n):
    out = []
    for bits in itertools.product((0, 1), repeat=n):
        if sum(bits) * 2 != n:
            continue
        if any(bits[i] == bits[i + 1] == bits[i + 2] for i in range(n - 2)):
            continue
        out.append(bits)
    return out


def random_grid(n, rng):
    lines = valid_lines(n)
    while True:
        rows = []
        nodes = [0]

        def ok(row):
            if row in rows:
                return False
            k = len(rows)
            for c in range(n):
                ones = sum(r[c] for r in rows) + row[c]
                if ones > n // 2 or (k + 1 - ones) > n // 2:
                    return False
                if k >= 2 and rows[-1][c] == rows[-2][c] == row[c]:
                    return False
            return True

        def go():
            nodes[0] += 1
            if nodes[0] > 20000:
                return False
            if len(rows) == n:
                cols = {tuple(r[c] for r in rows) for c in range(n)}
                return len(cols) == n
            cand = lines[:]
            rng.shuffle(cand)
            for row in cand:
                if ok(row):
                    rows.append(row)
                    if go():
                        return True
                    rows.pop()
            return False

        if go():
            return [list(r) for r in rows]


def solutions(n, givens, limit=2):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"x{r}_{c}") for r in range(n) for c in range(n)}
    for (r, c), v in givens.items():
        model.Add(x[(r, c)] == v)
    lines = [[(r, c) for c in range(n)] for r in range(n)] + \
            [[(r, c) for r in range(n)] for c in range(n)]
    for line in lines:
        model.Add(sum(x[k] for k in line) == n // 2)
        for i in range(n - 2):
            a, b, d = (x[k] for k in line[i:i + 3])
            model.AddBoolOr([a, b, d])
            model.AddBoolOr([a.Not(), b.Not(), d.Not()])
    for group in (lines[:n], lines[n:]):
        for l1, l2 in itertools.combinations(group, 2):
            diffs = []
            for k1, k2 in zip(l1, l2):
                b = model.NewBoolVar("")
                model.Add(x[k1] != x[k2]).OnlyEnforceIf(b)
                diffs.append(b)
            model.AddBoolOr(diffs)
    vs = list(x.values())
    sols = count_solutions(model, vs, limit)
    return [{k: s[x[k]] for k in x} for s in sols]


def make(n, difficulty, rng):
    g = random_grid(n, rng)
    full = {(r, c): g[r][c] for r in range(n) for c in range(n)}
    givens = dict(full)
    keep = {"easy": 0.45, "normal": 0.32, "hard": 0.0}[difficulty]
    order = list(givens)
    rng.shuffle(order)
    for k in order:
        if len(givens) <= keep * n * n:
            break
        trial = dict(givens)
        del trial[k]
        if len(solutions(n, trial)) == 1:
            givens = trial
    sols = solutions(n, givens)
    assert len(sols) == 1 and sols[0] == full
    return full, givens


def spec_lines(n, givens):
    return [" ".join(str(givens[(r, c)]) if (r, c) in givens else "." for c in range(n))
            for r in range(n)]


def answer_lines(n, full):
    return [" ".join(str(full[(r, c)]) for c in range(n)) for r in range(n)]


PLAN = [(6, "easy"), (6, "normal"), (6, "hard"), (8, "easy"), (8, "normal"), (8, "hard"),
        (10, "normal"), (10, "hard"), (14, "normal"), (14, "hard")]


def main():
    rng = random.Random(4242)
    puzzles = []
    for n, d in PLAN:
        full, givens = make(n, d, rng)
        puzzles.append(Puzzle(n, n, d, spec_lines(n, givens), answer_lines(n, full),
                              note=f"{len(givens)} given cells."))
        print(n, d, len(givens), flush=True)
    write_game(Game("BinairoClassic", "Binairo", "BN", "tools/gen/binairo_classic.py",
                    "BinairoClassic.grid"), puzzles)


if __name__ == "__main__":
    main()
