"""Kurodoko challenges: `python3 tools/gen/kurodoko.py`.

A solution is a random shading (no two shaded cells side by side, the unshaded cells
connected). Every unshaded cell first gets its number (how many cells it sees); the numbers are
then removed in random order while the solution stays unique: all the way for hard puzzles,
down to a share of the cells for easier ones.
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
    for s in cells:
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


def ray(n, m, k, d):
    """The cells from k (excluded) in direction d, up to the edge."""
    r, c = k
    out = []
    while True:
        r, c = r + d[0], c + d[1]
        if not (0 <= r < n and 0 <= c < m):
            return out
        out.append((r, c))


def visible(n, m, S, k):
    total = 1
    for d in DIRS:
        for y in ray(n, m, k, d):
            if y in S:
                break
            total += 1
    return total


def random_shading(n, m, rng, density):
    S = set()
    order = [(r, c) for r in range(n) for c in range(m)]
    rng.shuffle(order)
    for k in order:
        if len(S) >= density * n * m:
            break
        if any(y in S for y in nbrs(n, m, k)):
            continue
        rest = [x for x in order if x not in S and x != k]
        if connected(rest, n, m):
            S.add(k)
    return S


def solutions(n, m, clues, limit=2):
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(m)]
    x = {k: model.NewBoolVar(str(k)) for k in cells}
    for a in cells:
        for b in nbrs(n, m, a):
            if a < b:
                model.AddBoolOr([x[a].Not(), x[b].Not()])
    for k, v in clues.items():
        model.Add(x[k] == 0)
        seen = []
        for d in DIRS:
            prev = None
            for y in ray(n, m, k, d)[:v]:
                # s: every cell from k to y (included) is unshaded.
                s = model.NewBoolVar("")
                if prev is None:
                    model.Add(s == 1 - x[y])
                else:
                    model.AddBoolAnd([prev, x[y].Not()]).OnlyEnforceIf(s)
                    model.AddBoolOr([prev.Not(), x[y], s])
                seen.append(s)
                prev = s
        model.Add(sum(seen) == v - 1)

    def reject(sol):
        white = [k for k in cells if not sol[x[k]]]
        comps = components(white, n, m)
        if len(comps) <= 1:
            return False
        for C in comps:
            B = {y for c in C for y in nbrs(n, m, c) if y not in C}
            rest = [k for k in cells if k not in C and k not in B]
            c0 = next(iter(C))
            # With B shaded and c0 unshaded, c0's group lies in C: all else is shaded.
            model.AddBoolAnd([x[v] for v in rest]).OnlyEnforceIf([x[b] for b in B] + [x[c0].Not()])
        return True

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{k for k in cells if s[x[k]]} for s in sols]


def make(n, m, difficulty, rng):
    S = random_shading(n, m, rng, rng.uniform(0.24, 0.3))
    clues = {(r, c): visible(n, m, S, (r, c)) for r in range(n) for c in range(m)
             if (r, c) not in S}
    keep = {"easy": 0.3, "normal": 0.2, "hard": 0.0}[difficulty]
    order = list(clues)
    rng.shuffle(order)
    for k in order:
        if len(clues) <= keep * n * m:
            break
        trial = dict(clues)
        del trial[k]
        if len(solutions(n, m, trial)) == 1:
            clues = trial
    sols = solutions(n, m, clues)
    assert len(sols) == 1 and sols[0] == S
    return S, clues


def ch(v):
    return str(v) if v < 10 else chr(ord("a") + v - 10)


def spec_lines(n, m, clues):
    return [" ".join(ch(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, S, clues):
    return [" ".join("#" if (r, c) in S else ch(clues[(r, c)]) if (r, c) in clues else "."
                     for c in range(m)) for r in range(n)]


PLAN = [(5, 5, "easy"), (6, 6, "easy"), (7, 7, "easy"), (8, 8, "normal"), (9, 9, "normal"),
        (10, 10, "normal"), (11, 11, "hard"), (12, 12, "hard"), (13, 13, "hard"),
        (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        S, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), answer_lines(n, m, S, clues),
                              note=f"{len(clues)} numbers."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("Kurodoko", "Kurodoko", "KD", "tools/gen/kurodoko.py", "Kurodoko.shade"),
               puzzles)


if __name__ == "__main__":
    main()
