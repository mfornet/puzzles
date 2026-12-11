"""Shikaku challenges: `python3 tools/gen/shikaku.py`.

A random division into rectangles comes from merging, many times, two random rectangles that
share a whole side (starting from single cells), when they make a rectangle not too large (larger
ones for harder puzzles) and not too thin. Every rectangle gets its
number at a random cell. In Shikaku every rectangle needs its number, so no number can be
removed; instead, while a second solution exists (found single-threaded, so that the run is
repeatable), the number of a rectangle that the second solution places differently moves to a
cell of its rectangle outside the other placement.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def random_rectangles(n, m, rng, max_area, merges):
    """A division of the n×m grid into rectangles (r, c, h, w), none larger than `max_area`:
    from single cells, `merges` times two random rectangles that share a whole side and make a
    rectangle not too large and not too thin are merged (small ones are picked more often)."""
    rects = {(r, c, 1, 1) for r in range(n) for c in range(m)}
    for _ in range(merges):
        # Small rectangles first.
        pool = sorted(rects)
        a = rng.choices(pool, [1 / (x[2] * x[3]) ** 2 for x in pool])[0]
        r, c, h, w = a
        side = rng.randrange(2)
        if side == 0:  # the rectangle to the right
            b = next((x for x in rects if x[0] == r and x[2] == h and x[1] == c + w), None)
            u = (r, c, h, w + (b[3] if b else 0))
        else:  # the rectangle below
            b = next((x for x in rects if x[1] == c and x[3] == w and x[0] == r + h), None)
            u = (r, c, h + (b[2] if b else 0), w)
        if b is None or u[2] * u[3] > max_area or max(u[2:]) > 3 * min(u[2:]) + 1:
            continue
        rects -= {a, b}
        rects.add(u)
    return sorted(rects)


def cells_of(rect):
    r, c, h, w = rect
    return [(r + i, c + j) for i in range(h) for j in range(w)]


def candidates(n, m, clues):
    """For every number, the rectangles of that area containing it and no other number."""
    out = {}
    for (cr, cc), a in clues.items():
        opts = []
        for h in range(1, a + 1):
            if a % h:
                continue
            w = a // h
            for r in range(cr - h + 1, cr + 1):
                for c in range(cc - w + 1, cc + 1):
                    if r < 0 or c < 0 or r + h > n or c + w > m:
                        continue
                    rect = (r, c, h, w)
                    if all(k == (cr, cc) or k not in clues for k in cells_of(rect)):
                        opts.append(rect)
        out[(cr, cc)] = opts
    return out


def build_model(n, m, clues):
    model = cp_model.CpModel()
    cand = candidates(n, m, clues)
    x = {}
    cover = {(r, c): [] for r in range(n) for c in range(m)}
    for k, opts in cand.items():
        vs = []
        for rect in opts:
            v = model.NewBoolVar(str(rect))
            x[(k, rect)] = v
            vs.append(v)
            for cell in cells_of(rect):
                cover[cell].append(v)
        model.AddExactlyOne(vs)
    for vs in cover.values():
        model.AddExactlyOne(vs)
    return model, x


def solutions(n, m, clues, limit=2):
    model, x = build_model(n, m, clues)
    sols = count_solutions(model, list(x.values()), limit)
    return [{k: rect for (k, rect), v in x.items() if s[v]} for s in sols]


def other_solution(n, m, clues, intended):
    """A solution other than `intended`, found single-threaded (repeatable), or None."""
    model, x = build_model(n, m, clues)
    model.AddBoolOr([x[(k, rect)].Not() for k, rect in intended.items()])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 120
    st = solver.Solve(model)
    if st == cp_model.INFEASIBLE:
        return None
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return {k: rect for (k, rect), v in x.items() if solver.Value(v)}


def make(n, m, difficulty, rng):
    max_area, merges = {"easy": (6, 2), "normal": (10, 4), "hard": (16, 8)}[difficulty]
    while True:
        rects = random_rectangles(n, m, rng, max_area, merges * n * m)
        clue_at = [rng.choice(cells_of(rect)) for rect in rects]
        for _ in range(60):
            clues = {k: rect[2] * rect[3] for k, rect in zip(clue_at, rects)}
            intended = dict(zip(clue_at, rects))
            alt = other_solution(n, m, clues, intended)
            if alt is None:
                sols = solutions(n, m, clues)
                assert len(sols) == 1 and sols[0] == intended
                return rects, clues
            # A rectangle placed differently by `alt`: move its number out of the other place.
            moves = [(i, [k for k in cells_of(rect) if k not in cells_of(alt[clue_at[i]])])
                     for i, rect in enumerate(rects) if alt[clue_at[i]] != rect]
            i, outside = rng.choice(moves)
            clue_at[i] = rng.choice(outside)


def spec_lines(n, m, clues):
    return [" ".join(numchar(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def numchar(a):
    return str(a) if a < 10 else chr(ord("a") + a - 10)


def answer_lines(n, m, rects, clues):
    piece = {}
    for i, rect in enumerate(rects):
        for k in cells_of(rect):
            piece[k] = i
    out = []
    for i in range(2 * n + 1):
        row = []
        for j in range(2 * m + 1):
            r, c = (i - 1) // 2, (j - 1) // 2
            if i % 2 == 0 and j % 2 == 0:
                row.append("+")
            elif i % 2 == 0:  # the wall below cell (i/2 - 1, c)
                a, b = (i // 2 - 1, c), (i // 2, c)
                row.append("-" if a not in piece or b not in piece or piece[a] != piece[b]
                           else " ")
            elif j % 2 == 0:  # the wall right of cell (r, j/2 - 1)
                a, b = (r, j // 2 - 1), (r, j // 2)
                row.append("|" if a not in piece or b not in piece or piece[a] != piece[b]
                           else " ")
            else:
                row.append(numchar(clues[(r, c)]) if (r, c) in clues else " ")
        out.append("".join(row))
    return out


PLAN = [(5, 5, "easy"), (6, 6, "easy"), (7, 7, "normal"), (8, 8, "normal"), (10, 10, "normal"),
        (10, 10, "hard"), (12, 12, "normal"), (12, 12, "hard"), (15, 15, "normal"),
        (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        rects, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues),
                              answer_lines(n, m, rects, clues),
                              note=f"{len(clues)} numbers."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("Shikaku", "Shikaku", "SI", "tools/gen/shikaku.py", "Shikaku.walls"),
               puzzles)


if __name__ == "__main__":
    main()
