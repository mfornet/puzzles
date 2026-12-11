"""Heyawake challenges: `python3 tools/gen/heyawake.py`.

The rooms are random rectangles, placed from the top left (each at the first free cell, with a
random width and height that fit), one letter each (`a`–`z`, then `A`–`Z`). A solution is found
by the solver, for random costs of shading the cells. Every room first gets its number (how many
shaded cells it has); the numbers are then removed in random order while the solution stays
unique: all the way for hard puzzles, down to a share of the rooms for easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def nbrs(n, m, k):
    r, c = k
    for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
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


def random_rooms(n, m, rng):
    """room[(r, c)] = index of the room, rooms numbered in reading order of their corners."""
    while True:
        room = {}
        count = 0
        for r in range(n):
            for c in range(m):
                if (r, c) in room:
                    continue
                w = rng.choices([1, 2, 3, 4], [1, 3, 3, 1.5])[0]
                h = rng.choices([1, 2, 3, 4], [1, 3, 3, 1.5])[0]
                ww = 0
                while ww < w and c + ww < m and (r, c + ww) not in room:
                    ww += 1
                hh = min(h, n - r)
                for i in range(r, r + hh):
                    for j in range(c, c + ww):
                        room[(i, j)] = count
                count += 1
        if count <= len(LETTERS):
            return room, count


def segments(n, m, room):
    """The shortest runs of cells in a row or column that cross three rooms."""
    out = []
    lines = [[(r, c) for c in range(m)] for r in range(n)] + \
            [[(r, c) for r in range(n)] for c in range(m)]
    for line in lines:
        for a in range(len(line)):
            seen = []
            for b in range(a, len(line)):
                if room[line[b]] not in seen:
                    seen.append(room[line[b]])
                if len(seen) == 3:
                    out.append(line[a:b + 1])
                    break
    # Keep the minimal ones (no other one inside).
    sets = [frozenset(s) for s in out]
    return [s for s in set(sets) if not any(t < s for t in sets)]


def base_model(n, m, room):
    """The rules but the numbers, with connectivity left to `cut` (see `solutions`)."""
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(m)]
    x = {k: model.NewBoolVar(str(k)) for k in cells}
    for a in cells:
        for b in nbrs(n, m, a):
            if a < b:
                model.AddBoolOr([x[a].Not(), x[b].Not()])
    for seg in segments(n, m, room):
        model.AddBoolOr([x[k] for k in seg])

    def cut(sol):
        """Refuse a solution whose unshaded cells are not connected, cutting it off."""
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

    return model, cells, x, cut


def random_solution(n, m, room, rng):
    """A solution with at least 15% of the cells shaded, the cheapest for random costs."""
    model, cells, x, cut = base_model(n, m, room)
    model.Add(sum(x.values()) >= int(0.15 * n * m))
    model.Minimize(sum(rng.randint(0, 20) * x[k] for k in cells))
    sols = count_solutions(model, list(x.values()), 1, cut)
    return {k for k in cells if sols[0][x[k]]} if sols else None


def solutions(n, m, room, clues, limit=2):
    model, cells, x, cut = base_model(n, m, room)
    for i, v in clues.items():
        model.Add(sum(x[k] for k in cells if room[k] == i) == v)
    sols = count_solutions(model, list(x.values()), limit, cut)
    return [{k for k in cells if s[x[k]]} for s in sols]


def make(n, m, difficulty, rng):
    while True:
        room, count = random_rooms(n, m, rng)
        S = random_solution(n, m, room, rng)
        if S is None:
            continue
        clues = {i: sum(1 for k in S if room[k] == i) for i in range(count)}
        clues = {i: v for i, v in clues.items() if v <= 9}
        if len(solutions(n, m, room, clues)) == 1:
            break
    keep = {"easy": 0.6, "normal": 0.4, "hard": 0.0}[difficulty]
    order = list(clues)
    rng.shuffle(order)
    for i in order:
        if len(clues) <= keep * count:
            break
        trial = dict(clues)
        del trial[i]
        if len(solutions(n, m, room, trial)) == 1:
            clues = trial
    sols = solutions(n, m, room, clues)
    assert len(sols) == 1 and sols[0] == S
    return room, count, S, clues


def corner(n, m, room, i):
    return min(k for k in room if room[k] == i)


def spec_lines(n, m, room, clues):
    at = {corner(n, m, room, i): v for i, v in clues.items()}
    return ["".join(LETTERS[room[(r, c)]] + (str(at[(r, c)]) if (r, c) in at else " ")
                    for c in range(m)).rstrip() for r in range(n)]


def answer_lines(n, m, room, S):
    return [" ".join("#" if (r, c) in S else LETTERS[room[(r, c)]] for c in range(m))
            for r in range(n)]


PLAN = [(6, 6, "easy"), (7, 7, "easy"), (8, 8, "easy"), (8, 8, "normal"), (9, 9, "normal"),
        (10, 10, "normal"), (10, 10, "hard"), (11, 11, "hard"), (12, 12, "hard"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        room, count, S, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, room, clues),
                              answer_lines(n, m, room, S),
                              note=f"{count} rooms, {len(clues)} numbers."))
        print(n, m, d, count, len(clues), flush=True)
    write_game(Game("Heyawake", "Heyawake", "HY", "tools/gen/heyawake.py", "Heyawake.shade"),
               puzzles)


if __name__ == "__main__":
    main()
