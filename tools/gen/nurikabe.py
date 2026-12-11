"""Nurikabe challenges: `python3 tools/gen/nurikabe.py`.

A random solution comes from a random walk: starting from islands of one cell at the cells of
even row and column, random cells are flipped (shaded or unshaded) as long as the shaded cells
stay connected, no 2×2 block gets all shaded, and no island grows past a size cap (smaller for
easier puzzles). Every island gets its number at a random cell. In Nurikabe every island needs
its number, so no number can be removed; instead, while a second solution exists (found
single-threaded, so that the run is repeatable), either a number moves to a cell of its island
that the second solution shades, or a cell where the two solutions differ is flipped in the
intended one (when it stays a solution).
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


def valid_toggle(n, m, S, d, cap):
    """Whether flipping cell d keeps S (the shaded cells) a solution for some numbers, with
    islands of at most `cap` cells."""
    if d in S:
        rest = S - {d}
        if not connected(rest, n, m):
            return False
        white = {(r, c) for r in range(n) for c in range(m)} - rest
        size = next(len(C) for C in components(white, n, m) if d in C)
        return size <= cap
    T = S | {d}
    if not any(y in S for y in nbrs(n, m, d)):
        return False
    return not any(all(k in T for k in b) for b in blocks(n, m) if d in b)


def random_solution(n, m, rng, cap, keep1):
    """The shaded cells of a random solution: from islands of one cell at the cells of even
    row and column, a random walk of cell flips that keep it a solution. An island of one cell
    is shaded only with probability `keep1` (lower: fewer islands of one cell)."""
    S = {(r, c) for r in range(n) for c in range(m) if r % 2 or c % 2}
    cells = sorted((r, c) for r in range(n) for c in range(m))
    done = 0
    while done < 8 * n * m:
        d = rng.choice(cells)
        if d not in S and all(y in S for y in nbrs(n, m, d)) and rng.random() >= keep1:
            continue
        if valid_toggle(n, m, S, d, cap):
            S ^= {d}
            done += 1
    return S


def build(n, m, clues, cuts):
    """The rules for the numbers `clues` {cell: n}, with both connectivities left to the lazy
    cuts of `reject`. `cuts` keeps the cuts found, for later models of the same grid."""
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(m)]
    s = {k: model.NewBoolVar(f"s{k}") for k in cells}
    cl = sorted(clues)
    lab = {}  # (cell, clue index) -> bool: the cell is in that number's island
    for k in cells:
        opts = []
        for i, a in enumerate(cl):
            if abs(a[0] - k[0]) + abs(a[1] - k[1]) < clues[a]:
                v = model.NewBoolVar("")
                lab[(k, i)] = v
                opts.append(v)
        model.AddExactlyOne(opts + [s[k]])
    for i, a in enumerate(cl):
        model.Add(lab[(a, i)] == 1)
        model.Add(sum(v for (k, j), v in lab.items() if j == i) == clues[a])
    for a in cells:
        for b in nbrs(n, m, a):
            for i in range(len(cl)):
                if (a, i) in lab:
                    # a in island i and b unshaded: b in island i.
                    model.AddBoolOr([lab[(a, i)].Not(), s[b]] +
                                    ([lab[(b, i)]] if (b, i) in lab else []))
    for b in blocks(n, m):
        model.AddBoolOr([s[k].Not() for k in b])
    model.Add(sum(s.values()) == n * m - sum(clues.values()))

    def wall_cut(C, B):
        # With B unshaded and a cell of C shaded, the shaded group is C: all else is unshaded.
        rest = [k for k in cells if k not in C and k not in B]
        model.AddBoolAnd([s[v].Not() for v in rest]).OnlyEnforceIf(
            [s[b].Not() for b in B] + [s[min(C)]])

    def island_cut(C, B):
        # An island inside C has no number: with B shaded, C is all shaded.
        model.AddBoolAnd([s[c] for c in C]).OnlyEnforceIf([s[b] for b in B])

    for C, B in cuts["wall"]:
        wall_cut(C, B)
    for C, B in cuts["island"]:
        if not any(a in C for a in cl):
            island_cut(C, B)

    def reject(sol):
        bad = False
        shaded = [k for k in cells if sol[s[k]]]
        comps = components(shaded, n, m)
        if len(comps) > 1:
            bad = True
            for C in comps:
                B = frozenset(y for c in C for y in nbrs(n, m, c) if y not in C)
                wall_cut(C, B)
                cuts["wall"].add((frozenset(C), B))
        white = [k for k in cells if not sol[s[k]]]
        for C in components(white, n, m):
            if any(a in C for a in cl):
                continue
            bad = True
            B = frozenset(y for c in C for y in nbrs(n, m, c) if y not in C)
            island_cut(C, B)
            cuts["island"].add((frozenset(C), B))
        return bad

    return model, cells, s, reject


def solutions(n, m, clues, cuts, limit=2):
    """Up to `limit` shadings (sets of shaded cells) for the numbers `clues`."""
    model, cells, s, reject = build(n, m, clues, cuts)
    sols = count_solutions(model, list(s.values()), limit, reject)
    return [{k for k in cells if sol[s[k]]} for sol in sols]


def alternative(n, m, clues, S, cuts):
    """A shading other than S for the numbers `clues`, or None. Single-threaded, so that the
    answer (used for later choices) is repeatable."""
    model, cells, s, reject = build(n, m, clues, cuts)
    model.AddBoolOr([s[k].Not() if k in S else s[k] for k in cells])
    while True:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.random_seed = 1
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            return None
        assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        sol = {v: solver.Value(v) for v in s.values()}
        if not reject(sol):
            return {k for k in cells if sol[s[k]]}


def place(n, m, S, at, rng):
    """A number cell for every island of S: one of `at` inside it if any, else a random one."""
    white = {(r, c) for r in range(n) for c in range(m)} - S
    clues = {}
    for C in components(white, n, m):
        inside = sorted(a for a in at if a in C)
        clues[inside[0] if inside else rng.choice(sorted(C))] = len(C)
    return clues


def make(n, m, difficulty, rng):
    cap, keep1 = {"easy": (4, 0.5), "normal": (6, 0.3), "hard": (9, 0.15)}[difficulty]
    cuts = {"wall": set(), "island": set()}
    while True:
        S = random_solution(n, m, rng, cap, keep1)
        clues = place(n, m, S, [], rng)
        for _ in range(60):
            S2 = alternative(n, m, clues, S, cuts)
            if S2 is None:
                sols = solutions(n, m, clues, cuts)
                assert len(sols) == 1 and sols[0] == S
                return S, clues
            if rng.random() < 0.5:
                # Move a number to a cell of its island that S2 shades: S2 is then refused.
                white = {(r, c) for r in range(n) for c in range(m)} - S
                comps = components(white, n, m)
                moves = [(a, k) for a in sorted(clues) for C in comps if a in C
                         for k in sorted(C & S2)]
                a, k = rng.choice(moves)
                clues = {(k if b == a else b): v for b, v in clues.items()}
            else:
                # Flip a cell where S and S2 differ, if S stays a solution.
                diff = sorted(S ^ S2)
                rng.shuffle(diff)
                for d in diff:
                    if valid_toggle(n, m, S, d, cap):
                        S = S ^ {d}
                        clues = place(n, m, S, list(clues), rng)
                        break


def ch(v):
    return str(v) if v < 10 else chr(ord("a") + v - 10)


def spec_lines(n, m, clues):
    return [" ".join(ch(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, S, clues):
    return [" ".join("#" if (r, c) in S else ch(clues[(r, c)]) if (r, c) in clues else "."
                     for c in range(m)) for r in range(n)]


PLAN = [(5, 5, "easy"), (6, 6, "easy"), (7, 7, "easy"), (8, 8, "normal"), (9, 9, "normal"),
        (10, 10, "normal"), (10, 10, "hard"), (11, 11, "hard"), (12, 12, "hard"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        S, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), answer_lines(n, m, S, clues),
                              note=f"{len(clues)} numbers."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("Nurikabe", "Nurikabe", "NU", "tools/gen/nurikabe.py", "Nurikabe.shade"),
               puzzles)


if __name__ == "__main__":
    main()
