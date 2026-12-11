"""Dominosa challenges: `python3 tools/gen/dominosa.py`.

A random domino tiling of the (n + 1) × (n + 2) grid gets the pairs {a, b} (0 ≤ a ≤ b ≤ n) in
random order and orientation. While the numbers have another solution (found by a one-worker
solver, so that the run repeats), a domino of the tiling that the other solution does not use
swaps its pair with a random domino (and maybe turns it round). The final puzzle is checked
unique with `count_solutions`. Difficulty grows with n.
"""

import os
import random
import sys

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def random_tiling(R, C, rng):
    """A random domino tiling: the first free cell (row by row) is paired with its free right
    or lower neighbour, at random; start again on a dead end."""
    while True:
        taken, doms = set(), []
        for r in range(R):
            for c in range(C):
                if (r, c) in taken:
                    continue
                opts = [o for o in ((r, c + 1), (r + 1, c))
                        if o[0] < R and o[1] < C and o not in taken]
                if not opts:
                    break
                o = rng.choice(opts)
                taken |= {(r, c), o}
                doms.append(((r, c), o))
            else:
                continue
            break
        else:
            return doms


def model_of(R, C, num):
    model = cp_model.CpModel()
    place = {}
    for r in range(R):
        for c in range(C):
            for o in ((r, c + 1), (r + 1, c)):
                if o[0] < R and o[1] < C:
                    place[((r, c), o)] = model.NewBoolVar(f"d{r}_{c}_{o[0]}_{o[1]}")
    for r in range(R):
        for c in range(C):
            model.AddExactlyOne([v for (a, b), v in place.items() if (r, c) in (a, b)])
    by_pair = {}
    for (a, b), v in place.items():
        by_pair.setdefault(tuple(sorted((num[a], num[b]))), []).append(v)
    for x in range(R):
        for y in range(x, R):
            model.AddExactlyOne(by_pair.get((x, y), []))
    return model, place


def other_solution(R, C, num, doms):
    """Another solution than the tiling `doms`, found by one worker (repeatable), or None."""
    model, place = model_of(R, C, num)
    model.AddBoolOr([place[d].Not() for d in doms])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 3
    st = solver.Solve(model)
    if st == cp_model.INFEASIBLE:
        return None
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return [d for d, v in place.items() if solver.Value(v)]


def make(n, rng):
    R, C = n + 1, n + 2
    doms = random_tiling(R, C, rng)
    pairs = [(x, y) for x in range(n + 1) for y in range(x, n + 1)]
    rng.shuffle(pairs)
    assign = {d: p if rng.random() < 0.5 else p[::-1] for d, p in zip(doms, pairs)}
    while True:
        num = {}
        for (a, b), (x, y) in assign.items():
            num[a], num[b] = x, y
        alt = other_solution(R, C, num, doms)
        if alt is None:
            break
        d = rng.choice(sorted(set(doms) - set(alt)))
        e = rng.choice(doms)
        assign[d], assign[e] = assign[e], assign[d]
        if rng.random() < 0.5:
            assign[d] = assign[d][::-1]
    model, place = model_of(R, C, num)
    sols = count_solutions(model, list(place.values()), 2)
    assert len(sols) == 1 and {d for d, v in place.items() if sols[0][v]} == set(doms)
    return doms, num


def spec_lines(R, C, num):
    return [" ".join(str(num[(r, c)]) for c in range(C)) for r in range(R)]


def answer_lines(R, C, doms):
    ch = {}
    for (a, b) in doms:
        if a[0] == b[0]:
            ch[a], ch[b] = ">", "<"
        else:
            ch[a], ch[b] = "v", "^"
    return [" ".join(ch[(r, c)] for c in range(C)) for r in range(R)]


PLAN = [(3, "easy"), (4, "easy"), (4, "easy"), (5, "normal"), (5, "normal"), (6, "normal"),
        (6, "hard"), (7, "hard"), (8, "hard"), (9, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, diff in PLAN:
        doms, num = make(n, rng)
        R, C = n + 1, n + 2
        puzzles.append(Puzzle(R, C, diff, spec_lines(R, C, num), answer_lines(R, C, doms),
                              note=f"Numbers 0–{n}, {len(doms)} dominoes."))
        print(n, diff, flush=True)
    write_game(Game("Dominosa", "Dominosa", "DO", "tools/gen/dominosa.py",
                    "Dominosa.dominoes"), puzzles)


if __name__ == "__main__":
    main()
