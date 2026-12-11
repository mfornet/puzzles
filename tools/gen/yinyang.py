"""Yin-Yang challenges: `python3 tools/gen/yinyang.py`.

A random solution is the cheapest the solver finds, in a fixed (deterministic) time, for random
costs of making the cells black. Every cell is first given; the givens are then removed in random
order while the solution stays unique: all the way for hard puzzles, down to a share of the cells
for easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def nbrs(n, m, k):
    r, c = k
    for dr, dc in DIRS:
        if 0 <= r + dr < n and 0 <= c + dc < m:
            yield (r + dr, c + dc)


def components(cells, n, m):
    cells = set(cells)
    seen, comps = set(), []
    for s in sorted(cells):
        if s in seen:
            continue
        comp, stack = {s}, [s]
        seen.add(s)
        while stack:
            x = stack.pop()
            for y in nbrs(n, m, x):
                if y in cells and y not in seen:
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        comps.append(comp)
    return comps


def connected(cells, n, m):
    return len(components(cells, n, m)) <= 1


def blocks(n, m):
    return [[(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)]
            for r in range(n - 1) for c in range(m - 1)]


def build(n, m, given, cuts):
    """The rules for the givens {cell: black?}, with connectivity left to the lazy cuts of
    `reject`. `cuts` keeps the cuts found (they hold whatever the givens), for later models."""
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(m)]
    x = {k: model.NewBoolVar(str(k)) for k in cells}
    for k, v in given.items():
        model.Add(x[k] == int(v))
    for b in blocks(n, m):
        model.AddBoolOr([x[k] for k in b])
        model.AddBoolOr([x[k].Not() for k in b])
        # Redundant: no 2×2 checkerboard (the two diagonals could not both be connected).
        a, b_, c, d = b
        model.AddBoolOr([x[a].Not(), x[d].Not(), x[b_], x[c]])
        model.AddBoolOr([x[a], x[d], x[b_].Not(), x[c].Not()])
    # Redundant: going round the border, the colour changes at most twice (else the black and
    # the white connections would cross).
    border = ([(0, c) for c in range(m)] + [(r, m - 1) for r in range(1, n)] +
              [(n - 1, c) for c in range(m - 2, -1, -1)] + [(r, 0) for r in range(n - 2, 0, -1)])
    changes = []
    for i, k in enumerate(border):
        k2 = border[(i + 1) % len(border)]
        ch = model.NewBoolVar("")
        model.AddBoolXOr([x[k], x[k2], ch.Not()])
        changes.append(ch)
    model.Add(sum(changes) <= 2)

    def lit(k, colour):
        return x[k] if colour else x[k].Not()

    def cut(C, Bd, colour):
        # With the cells around C of the other colour and a cell of C of this one, that cell's
        # group is C: all else has the other colour.
        rest = [k for k in cells if k not in C and k not in Bd]
        model.AddBoolAnd([lit(v, not colour) for v in rest]).OnlyEnforceIf(
            [lit(b, not colour) for b in Bd] + [lit(min(C), colour)])

    for c in cuts:
        cut(*c)

    def reject(sol):
        bad = False
        for colour in (True, False):
            mine = [k for k in cells if bool(sol[x[k]]) == colour]
            comps = components(mine, n, m)
            if len(comps) <= 1:
                continue
            bad = True
            for C in comps:
                Bd = frozenset(y for c in C for y in nbrs(n, m, c) if y not in C)
                cut(C, Bd, colour)
                cuts.append((frozenset(C), Bd, colour))
        return bad

    return model, cells, x, reject


def solutions(n, m, given, cuts, limit=2):
    """Up to `limit` solutions (sets of black cells) for the givens."""
    model, cells, x, reject = build(n, m, given, cuts)
    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{k for k in cells if s[x[k]]} for s in sols]


def unique(n, m, given, B, cuts):
    """Whether B is the only solution for the givens (B being one)."""
    model, cells, x, reject = build(n, m, given, cuts)
    model.AddBoolOr([x[k].Not() if k in B else x[k] for k in cells])
    return not count_solutions(model, list(x.values()), 1, reject)


def random_solution(n, m, rng, cuts):
    """The black cells of a solution, the cheapest found for random costs of the cells.
    Single-threaded with a deterministic time limit, so that it is repeatable."""
    model, cells, x, reject = build(n, m, {}, cuts)
    model.Minimize(sum(rng.randint(-10, 10) * x[k] for k in cells))
    while True:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.random_seed = 1
        solver.parameters.max_deterministic_time = 2
        st = solver.Solve(model)
        assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        sol = {v: solver.Value(v) for v in x.values()}
        if not reject(sol):
            return {k for k in cells if sol[x[k]]}


def make(n, m, difficulty, rng):
    cuts = []
    B = random_solution(n, m, rng, cuts)
    given = {(r, c): (r, c) in B for r in range(n) for c in range(m)}
    keep = {"easy": 0.4, "normal": 0.25, "hard": 0.0}[difficulty]
    order = sorted(given)
    rng.shuffle(order)
    for k in order:
        if len(given) <= keep * n * m:
            break
        trial = dict(given)
        del trial[k]
        if unique(n, m, trial, B, cuts):
            given = trial
    sols = solutions(n, m, given, cuts)
    assert len(sols) == 1 and sols[0] == B
    return B, given


def spec_lines(n, m, given):
    return [" ".join(("#" if given[(r, c)] else "o") if (r, c) in given else "."
                     for c in range(m)) for r in range(n)]


def answer_lines(n, m, B):
    return [" ".join("#" if (r, c) in B else "o" for c in range(m)) for r in range(n)]


PLAN = [(6, 6, "easy"), (7, 7, "easy"), (8, 8, "easy"), (8, 8, "normal"), (9, 9, "normal"),
        (10, 10, "normal"), (10, 10, "hard"), (12, 12, "hard"), (13, 13, "hard"),
        (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        B, given = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, given), answer_lines(n, m, B),
                              note=f"{len(given)} given cells."))
        print(n, m, d, len(given), flush=True)
    write_game(Game("YinYang", "Yin-Yang", "YY", "tools/gen/yinyang.py", "YinYang.colour"),
               puzzles)


if __name__ == "__main__":
    main()
