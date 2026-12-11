"""Lollipops challenges: `python3 tools/gen/lollipops.py`.

A full solution is picked by the solver from the rules alone (one thread, random weights on the
filled cells to maximize, so that the same solution comes back every run and the grid is well
filled). Its parts are the clues, kept only if they allow no other solution (some cell could
take a lollipop of its own otherwise); then clues are removed in random order while the solution
stays the only one: all that can go for hard puzzles, fewer for easier ones (see `keep`).
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

E, O, H, V = 0, 1, 2, 3
CH = {E: ".", O: "O", H: "-", V: "|"}


def base_model(n, m):
    model = cp_model.CpModel()
    x = {(r, c, t): model.NewBoolVar(f"x{r}_{c}_{t}") for r in range(n) for c in range(m)
         for t in range(4)}
    for r in range(n):
        for c in range(m):
            model.AddExactlyOne(x[r, c, t] for t in range(4))

    def at(r, c, t):
        return x[r, c, t] if 0 <= r < n and 0 <= c < m else None

    for r in range(n):
        for c in range(m):
            hn = [at(r, c + d, E) for d in (-1, 1) if at(r, c + d, E) is not None]
            vn = [at(r + d, c, E) for d in (-1, 1) if at(r + d, c, E) is not None]
            filled = [k.Not() for k in hn + vn]
            # A part touches exactly one part.
            model.Add(sum(filled) == 1).OnlyEnforceIf(x[r, c, E].Not())
            hk = [(r, c + d) for d in (-1, 1) if 0 <= c + d < m]
            vk = [(r + d, c) for d in (-1, 1) if 0 <= r + d < n]
            # A circle: its horizontal neighbours are lines `-` or empty, vertical ones `|` or
            # empty.
            for k in hk:
                model.AddBoolOr([x[k + (E,)], x[k + (H,)]]).OnlyEnforceIf(x[r, c, O])
            for k in vk:
                model.AddBoolOr([x[k + (E,)], x[k + (V,)]]).OnlyEnforceIf(x[r, c, O])
            # A horizontal line: vertical neighbours empty, horizontal ones a circle or empty.
            for k in vk:
                model.AddImplication(x[r, c, H], x[k + (E,)])
            for k in hk:
                model.AddBoolOr([x[k + (E,)], x[k + (O,)]]).OnlyEnforceIf(x[r, c, H])
            for k in hk:
                model.AddImplication(x[r, c, V], x[k + (E,)])
            for k in vk:
                model.AddBoolOr([x[k + (E,)], x[k + (O,)]]).OnlyEnforceIf(x[r, c, V])
    # Separation along rows and columns.
    lines = [[(r, c) for c in range(m)] for r in range(n)] + \
        [[(r, c) for r in range(n)] for c in range(m)]
    for line in lines:
        for i in range(len(line)):
            for j in range(i + 1, len(line)):
                for t in (O, H, V):
                    model.AddBoolOr([x[line[i] + (t,)].Not(), x[line[j] + (t,)].Not()] +
                                    [x[k + (E,)].Not() for k in line[i + 1:j]])
    return model, x


def random_solution(n, m, rng):
    model, x = base_model(n, m)
    model.Maximize(sum(rng.randrange(1, 100) * x[r, c, E].Not()
                       for r in range(n) for c in range(m)))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = rng.randrange(1000)
    solver.parameters.max_deterministic_time = 3
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return {(r, c): t for r in range(n) for c in range(m) for t in range(4)
            if solver.Value(x[r, c, t])}


def unique(n, m, clues):
    model, x = base_model(n, m)
    for k, t in clues.items():
        model.Add(x[k + (t,)] == 1)
    sols = count_solutions(model, list(x.values()), 2)
    return len(sols) == 1


def make(n, m, difficulty, rng):
    while True:
        sol = random_solution(n, m, rng)
        clues = {k: t for k, t in sol.items() if t != E}
        if not unique(n, m, clues):
            print("  full clues not unique, again", flush=True)
            continue
        keep = {"easy": 0.6, "normal": 0.4, "hard": 0.0}[difficulty]
        target = keep * len(clues)
        order = sorted(clues)
        rng.shuffle(order)
        for k in order:
            if len(clues) <= target:
                break
            trial = dict(clues)
            del trial[k]
            if unique(n, m, trial):
                clues = trial
        return sol, clues


def lines_of(n, m, g):
    return [" ".join(CH[g.get((r, c), E)] for c in range(m)) for r in range(n)]


PLAN = [(6, 6, "easy"), (6, 6, "normal"), (6, 6, "hard"), (8, 8, "easy"), (8, 8, "normal"),
        (8, 8, "hard"), (10, 10, "easy"), (10, 10, "normal"), (10, 10, "hard"),
        (10, 10, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        sol, clues = make(n, m, d, rng)
        nl = sum(1 for t in sol.values() if t == O)
        puzzles.append(Puzzle(n, m, d, lines_of(n, m, clues), lines_of(n, m, sol),
                              note=f"{nl} lollipops, {len(clues)} given parts."))
        print(n, m, d, nl, len(clues), flush=True)
    write_game(Game("Lollipops", "Lollipops", "LO", "tools/gen/lollipops.py",
                    "Lollipops.parts"), puzzles)


if __name__ == "__main__":
    main()
