"""Minesweeper challenges: `python3 tools/gen/minesweeper.py`.

Random mines (about a fifth of the cells) give a number in every other cell. The numbers are
then removed in random order while the mines stay the only solution: all the way for hard
puzzles, down to a share of the cells for easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def around(n, m, r, c):
    return [(i, j) for i in range(r - 1, r + 2) for j in range(c - 1, c + 2)
            if 0 <= i < n and 0 <= j < m and (i, j) != (r, c)]


def build(n, m, clues):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"{r},{c}") for r in range(n) for c in range(m)}
    for (r, c), k in clues.items():
        model.Add(x[(r, c)] == 0)
        model.Add(sum(x[k2] for k2 in around(n, m, r, c)) == k)
    return model, x


def unique(n, m, clues, M):
    """Whether the mines M are the only solution with these numbers (one solve)."""
    model, x = build(n, m, clues)
    model.AddBoolOr([x[k].Not() if k in M else x[k] for k in x])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return st == cp_model.INFEASIBLE


def make(n, m, difficulty, rng):
    while True:
        M = {(r, c) for r in range(n) for c in range(m) if rng.random() < 0.2}
        clues = {(r, c): sum(k in M for k in around(n, m, r, c))
                 for r in range(n) for c in range(m) if (r, c) not in M}
        if unique(n, m, clues, M):
            break
    keep = {"easy": 0.6, "normal": 0.45, "hard": 0.0}[difficulty]
    order = list(clues)
    rng.shuffle(order)
    for k in order:
        if len(clues) <= keep * n * m:
            break
        trial = dict(clues)
        del trial[k]
        if unique(n, m, trial, M):
            clues = trial
    model, x = build(n, m, clues)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and {k for k in x if sols[0][x[k]]} == M
    return M, clues


def spec_lines(n, m, clues):
    return [" ".join(str(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, M, clues):
    return [" ".join("*" if (r, c) in M else str(clues[(r, c)]) if (r, c) in clues else "."
                     for c in range(m)) for r in range(n)]


PLAN = [(5, 5, "easy"), (5, 5, "normal"), (5, 5, "hard"), (7, 7, "easy"), (7, 7, "normal"),
        (7, 7, "hard"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "hard"), (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        M, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), answer_lines(n, m, M, clues),
                              note=f"{len(clues)} numbers, {len(M)} mines."))
        print(n, m, d, len(clues), len(M), flush=True)
    write_game(Game("Minesweeper", "Minesweeper", "MS", "tools/gen/minesweeper.py",
                    "Minesweeper.mines"), puzzles)


if __name__ == "__main__":
    main()
