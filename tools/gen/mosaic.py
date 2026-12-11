"""Mosaic challenges: `python3 tools/gen/mosaic.py`.

A random shading (about half the cells) gives a number in every cell. The numbers are then
removed in random order while the shading stays the only one: all the way for hard puzzles,
down to a share of the cells for easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def block(n, m, r, c):
    return [(i, j) for i in range(r - 1, r + 2) for j in range(c - 1, c + 2)
            if 0 <= i < n and 0 <= j < m]


def build(n, m, clues):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"{r},{c}") for r in range(n) for c in range(m)}
    for (r, c), k in clues.items():
        model.Add(sum(x[k2] for k2 in block(n, m, r, c)) == k)
    return model, x


def unique(n, m, clues, S):
    """Whether the shading S is the only one with these numbers (one solve)."""
    model, x = build(n, m, clues)
    model.AddBoolOr([x[k].Not() if k in S else x[k] for k in x])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return st == cp_model.INFEASIBLE


def make(n, m, difficulty, rng):
    while True:
        S = {(r, c) for r in range(n) for c in range(m) if rng.random() < 0.5}
        clues = {(r, c): sum(k in S for k in block(n, m, r, c)) for r in range(n) for c in range(m)}
        if unique(n, m, clues, S):
            break
    keep = {"easy": 0.7, "normal": 0.55, "hard": 0.0}[difficulty]
    order = list(clues)
    rng.shuffle(order)
    for k in order:
        if len(clues) <= keep * n * m:
            break
        trial = dict(clues)
        del trial[k]
        if unique(n, m, trial, S):
            clues = trial
    model, x = build(n, m, clues)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and {k for k in x if sols[0][x[k]]} == S
    return S, clues


def spec_lines(n, m, clues):
    return [" ".join(str(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, S):
    return [" ".join("#" if (r, c) in S else "." for c in range(m)) for r in range(n)]


PLAN = [(5, 5, "easy"), (5, 5, "normal"), (5, 5, "hard"), (7, 7, "easy"), (7, 7, "normal"),
        (7, 7, "hard"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "hard"), (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        S, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), answer_lines(n, m, S),
                              note=f"{len(clues)} numbers."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("Mosaic", "Mosaic", "MO", "tools/gen/mosaic.py", "Mosaic.shading"), puzzles)


if __name__ == "__main__":
    main()
