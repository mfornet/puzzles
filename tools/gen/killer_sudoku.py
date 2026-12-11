"""Killer Sudoku challenges: `python3 tools/gen/killer_sudoku.py`.

A random full sudoku is found by the solver (one thread, so that it does not depend on timing;
the first row is fixed to a random order of the numbers). The cages start as single cells; then
random pairs of neighbouring cages are merged, when their numbers are different and the merged
cage is not too big, as long as the cage sums keep the solution unique: until no merge is
possible for hard puzzles, down to a given number of cages for easier ones. There are no given
numbers.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def box(br, bc, r, c):
    return r // br * br + c // bc


def model_of(br, bc, cages, g):
    """The sudoku with the cages (lists of cells) and their sums taken from `g`."""
    n = br * bc
    model = cp_model.CpModel()
    x = {(r, c): model.NewIntVar(1, n, f"x{r}_{c}") for r in range(n) for c in range(n)}
    for i in range(n):
        model.AddAllDifferent([x[(i, j)] for j in range(n)])
        model.AddAllDifferent([x[(j, i)] for j in range(n)])
        model.AddAllDifferent([x[(r, c)] for r in range(n) for c in range(n)
                               if box(br, bc, r, c) == i])
    for cage in cages:
        if len(cage) > 1:
            model.AddAllDifferent([x[k] for k in cage])
        model.Add(sum(x[k] for k in cage) == sum(g[r][c] for r, c in cage))
    return model, x


def full_solution(br, bc, rng):
    n = br * bc
    first = list(range(1, n + 1))
    rng.shuffle(first)
    model, x = model_of(br, bc, [], None)
    for c in range(n):
        model.Add(x[(0, c)] == first[c])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = rng.randrange(1000)
    assert solver.Solve(model) in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return [[solver.Value(x[(r, c)]) for c in range(n)] for r in range(n)]


def unique(br, bc, cages, g):
    model, x = model_of(br, bc, cages, g)
    return len(count_solutions(model, list(x.values()), 2)) == 1


def make(br, bc, difficulty, rng, max_size, target):
    """`target`: stop merging at this many cages (0: merge while possible)."""
    n = br * bc
    g = full_solution(br, bc, rng)
    cage_of = {(r, c): i for i, (r, c) in enumerate((r, c) for r in range(n) for c in range(n))}
    cages = {i: [k] for k, i in cage_of.items()}
    tried = set()
    while target == 0 or len(cages) > target:
        pairs = set()
        for (r, c), i in cage_of.items():
            for k in ((r + 1, c), (r, c + 1)):
                j = cage_of.get(k)
                if j is not None and j != i:
                    pairs.add((min(i, j), max(i, j)))
        cand = []
        for i, j in sorted(pairs):
            key = (tuple(sorted(cages[i])), tuple(sorted(cages[j])))
            if key in tried or len(cages[i]) + len(cages[j]) > max_size:
                continue
            if {g[r][c] for r, c in cages[i]} & {g[r][c] for r, c in cages[j]}:
                continue
            cand.append((i, j, key))
        if not cand:
            break
        i, j, key = rng.choice(cand)
        tried.add(key)
        merged = {k: v for k, v in cages.items() if k != j}
        merged[i] = cages[i] + cages[j]
        if unique(br, bc, list(merged.values()), g):
            cages = merged
            for k in cages[i]:
                cage_of[k] = i
    cl = list(cages.values())
    assert len(cl) <= len(LETTERS)
    model, x = model_of(br, bc, cl, g)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and all(sols[0][x[(r, c)]] == g[r][c] for r in range(n) for c in range(n))
    return g, cl


def spec_lines(n, g, cages):
    # Letters in the order of the first cell of each cage.
    cages = sorted(cages, key=min)
    letter = {}
    for i, cage in enumerate(cages):
        for k in cage:
            letter[k] = LETTERS[i]
    out = [" ".join(letter[(r, c)] for c in range(n)) for r in range(n)]
    entries = [f"{LETTERS[i]}={sum(g[r][c] for r, c in cage)}" for i, cage in enumerate(cages)]
    for i in range(0, len(entries), 10):
        out.append(" ".join(entries[i:i + 10]))
    return out


def answer_lines(g):
    return [" ".join(map(str, row)) for row in g]


# (box rows, box cols, difficulty, largest cage, cages to stop at (0: as few as possible))
PLAN = [(2, 2, "easy", 3, 8), (2, 3, "easy", 4, 16), (2, 3, "normal", 4, 12), (2, 3, "hard", 5, 0),
        (3, 3, "easy", 4, 40), (3, 3, "normal", 4, 32), (3, 3, "normal", 5, 30),
        (3, 3, "hard", 5, 0), (3, 3, "hard", 5, 0), (3, 3, "hard", 6, 0)]


def main():
    rng = random.Random(2026)
    puzzles = []
    for br, bc, d, size, target in PLAN:
        n = br * bc
        g, cages = make(br, bc, d, rng, size, target)
        puzzles.append(Puzzle(n, n, d, spec_lines(n, g, cages), answer_lines(g),
                              note=f"Boxes of {br} rows and {bc} columns, {len(cages)} cages, no given numbers.",
                              spec_type=f"{br} {bc}"))
        print(n, d, len(cages), flush=True)
    write_game(Game("KillerSudoku", "Killer Sudoku", "KL", "tools/gen/killer_sudoku.py",
                    "KillerSudoku.grid", spec_type=lambda p: f"KillerSudoku.Spec {p.spec_type}"),
               puzzles)


if __name__ == "__main__":
    main()
