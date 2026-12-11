"""Tapa challenges: `python3 tools/gen/tapa.py`.

A random solution comes from a random walk: starting from shaded rows (every third row, joined
by the first or last column in turn), random cells are flipped (shading a bit less often than
unshading) as long as the shaded cells stay connected and no 2×2 block gets all shaded. Every unshaded cell first gets its clue (the runs
of shaded cells around it); the clues are then removed in random order while the solution stays
unique: all the way for hard puzzles, down to a share of the cells for easier ones.
"""

import itertools
import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1))
# The 8 cells around a cell, clockwise from the top left (as `Tapa.ring`).
RING = ((-1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0), (1, -1), (0, -1))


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


def ring(n, m, k):
    """The 8 positions around k, None for those off the grid."""
    r, c = k
    return [(r + dr, c + dc) if 0 <= r + dr < n and 0 <= c + dc < m else None
            for dr, dc in RING]


def cycle_runs(bits):
    """The sorted lengths of the runs of 1s of `bits`, read as a cycle (as `Tapa.cycleRuns`)."""
    if all(bits):
        return (len(bits),)
    i = bits.index(0)
    runs, acc = [], 0
    for b in bits[i:] + bits[:i]:
        if b:
            acc += 1
        else:
            if acc:
                runs.append(acc)
            acc = 0
    if acc:
        runs.append(acc)
    return tuple(sorted(runs))


def clue_of(n, m, S, k):
    return cycle_runs([1 if p is not None and p in S else 0 for p in ring(n, m, k)])


def random_solution(n, m, rng):
    """The shaded cells of a random solution (see the module doc)."""
    cells = [(r, c) for r in range(n) for c in range(m)]
    S = set()
    rows = list(range(1, n, 3))
    for i, r in enumerate(rows):
        S |= {(r, c) for c in range(m)}
        if i + 1 < len(rows):
            c = 0 if i % 2 == 0 else m - 1
            S |= {(rr, c) for rr in range(r, rows[i + 1])}
    done = 0
    while done < 10 * n * m:
        d = rng.choice(cells)
        if d in S:
            if not connected(S - {d}, n, m):
                continue
        else:
            if rng.random() > 0.7:  # shade less often than unshade: about half shaded
                continue
            if not any(y in S for y in nbrs(n, m, d)):
                continue
            if any(all(k in S or k == d for k in b) for b in blocks(n, m) if d in b):
                continue
        S ^= {d}
        done += 1
    return S


def solutions(n, m, clues, limit=2):
    """Up to `limit` solutions (sets of shaded cells) for the clues {cell: sorted runs}."""
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(m)]
    x = {k: model.NewBoolVar(str(k)) for k in cells}
    for b in blocks(n, m):
        model.AddBoolOr([x[k].Not() for k in b])
    for k, runs in clues.items():
        model.Add(x[k] == 0)
        pos = ring(n, m, k)
        on = [i for i, p in enumerate(pos) if p is not None]
        allowed = []
        for bits in itertools.product((0, 1), repeat=len(on)):
            full = [0] * 8
            for i, b in zip(on, bits):
                full[i] = b
            if cycle_runs(full) == runs or (runs == (0,) and not any(full)):
                allowed.append(bits)
        model.AddAllowedAssignments([x[pos[i]] for i in on], allowed)

    def reject(sol):
        shaded = [k for k in cells if sol[x[k]]]
        comps = components(shaded, n, m)
        if len(comps) <= 1:
            return False
        for C in comps:
            B = {y for c in C for y in nbrs(n, m, c) if y not in C}
            rest = [k for k in cells if k not in C and k not in B]
            c0 = min(C)
            # With B unshaded and c0 shaded, c0's group is C: all else is unshaded.
            model.AddBoolAnd([x[v].Not() for v in rest]).OnlyEnforceIf(
                [x[b].Not() for b in B] + [x[c0]])
        return True

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{k for k in cells if s[x[k]]} for s in sols]


def make(n, m, difficulty, rng):
    S = random_solution(n, m, rng)
    clues = {(r, c): clue_of(n, m, S, (r, c)) or (0,) for r in range(n) for c in range(m)
             if (r, c) not in S}
    keep = {"easy": 0.25, "normal": 0.15, "hard": 0.0}[difficulty]
    order = sorted(clues)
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


def field(text):
    return text.ljust(5)


def spec_lines(n, m, clues, S=None):
    out = []
    for r in range(n):
        line = ""
        for c in range(m):
            k = (r, c)
            if k in clues:
                # The numbers of the clue, largest first.
                t = "".join(str(v) for v in sorted(clues[k], reverse=True))
            elif S is not None and k in S:
                t = "#"
            else:
                t = "."
            line += field(t)
        out.append(line.rstrip())
    return out


PLAN = [(6, 6, "easy"), (7, 7, "easy"), (8, 8, "easy"), (8, 8, "normal"), (9, 9, "normal"),
        (10, 10, "normal"), (10, 10, "hard"), (11, 11, "hard"), (12, 12, "hard"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        S, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), spec_lines(n, m, clues, S),
                              note=f"{len(clues)} clues."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("Tapa", "Tapa", "TA", "tools/gen/tapa.py", "Tapa.shade"), puzzles)


if __name__ == "__main__":
    main()
