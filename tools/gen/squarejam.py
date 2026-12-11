"""Square Jam challenges: `python3 tools/gen/squarejam.py`.

A random division into squares is built row by row, by a randomized depth first search: the
first cell not yet covered is the top left cell of a square of random side (larger ones for
harder puzzles), and the search backs up when four squares would meet at a point. Every cell
then gets the side of its square, and the numbers are removed in random order while the
solution stays unique: all the way for hard puzzles, down to a share of the cells for easier
ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


class Restart(Exception):
    pass


def random_squares(n, m, rng, weights):
    """A division of the n×m grid into squares (r, c, s), no four meeting at a point. `weights`
    gives the weight of each side 1, 2, …"""
    while True:
        cover = [[None] * m for _ in range(n)]
        squares = []
        budget = [20000]

        def first_free():
            for r in range(n):
                for c in range(m):
                    if cover[r][c] is None:
                        return r, c
            return None

        def plus_at(r, c):
            """Whether the squares of the cells above-left, above and left of cell (r, c) all have
            the point (r, c) as a corner (then a square starting at (r, c) makes a `+`)."""
            if r == 0 or c == 0:
                return False
            a = squares[cover[r - 1][c - 1]]
            b = squares[cover[r - 1][c]]
            d = squares[cover[r][c - 1]]
            return (a[0] + a[2] == r and a[1] + a[2] == c and b[0] + b[2] == r and b[1] == c
                    and d[0] == r and d[1] + d[2] == c)

        def go():
            budget[0] -= 1
            if budget[0] < 0:
                raise Restart
            k = first_free()
            if k is None:
                return True
            r, c = k
            if plus_at(r, c):
                return False
            sides = [s for s in range(1, len(weights) + 1)
                     if r + s <= n and c + s <= m
                     and all(cover[r][c + j] is None for j in range(s))]
            order = []
            ws = [weights[s - 1] for s in sides]
            while sides:
                i = rng.choices(range(len(sides)), ws)[0]
                order.append(sides.pop(i))
                ws.pop(i)
            for s in order:
                for i in range(s):
                    for j in range(s):
                        cover[r + i][c + j] = len(squares)
                squares.append((r, c, s))
                if go():
                    return True
                squares.pop()
                for i in range(s):
                    for j in range(s):
                        cover[r + i][c + j] = None
            return False

        try:
            if go():
                return squares
        except Restart:
            pass


def cells_of(sq):
    r, c, s = sq
    return [(r + i, c + j) for i in range(s) for j in range(s)]


def corners(sq):
    r, c, s = sq
    return [(r, c), (r + s, c), (r, c + s), (r + s, c + s)]


def solutions(n, m, clues, limit=2):
    model = cp_model.CpModel()
    x = {}
    cover = {(r, c): [] for r in range(n) for c in range(m)}
    at = {}
    for s in range(1, min(n, m) + 1):
        for r in range(n - s + 1):
            for c in range(m - s + 1):
                sq = (r, c, s)
                if any(clues.get(k, s) != s for k in cells_of(sq)):
                    continue
                v = x[sq] = model.NewBoolVar(str(sq))
                for k in cells_of(sq):
                    cover[k].append(v)
                for p in corners(sq):
                    at.setdefault(p, []).append(v)
    for vs in cover.values():
        model.AddExactlyOne(vs)
    for (i, j), vs in at.items():
        if 0 < i < n and 0 < j < m:
            model.Add(sum(vs) <= 3)
    sols = count_solutions(model, list(x.values()), limit)
    return [sorted(sq for sq, v in x.items() if s[v]) for s in sols]


def make(n, m, difficulty, rng):
    weights, keep = {"easy": ([3, 4, 2], 0.5), "normal": ([3, 4, 3, 2], 0.25),
                     "hard": ([3, 4, 3, 2, 1], 0.0)}[difficulty]
    squares = random_squares(n, m, rng, weights)
    full = {k: sq[2] for sq in squares for k in cells_of(sq)}
    assert solutions(n, m, full) == [sorted(squares)]
    clues = dict(full)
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
    assert len(sols) == 1 and sols[0] == sorted(squares)
    return squares, clues


def numchar(a):
    return str(a) if a < 10 else chr(ord("a") + a - 10)


def spec_lines(n, m, clues):
    return [" ".join(numchar(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, squares, clues):
    piece = {k: i for i, sq in enumerate(squares) for k in cells_of(sq)}

    def wall(a, b):
        return a not in piece or b not in piece or piece[a] != piece[b]

    out = []
    for i in range(2 * n + 1):
        row = []
        for j in range(2 * m + 1):
            r, c = (i - 1) // 2, (j - 1) // 2
            if i % 2 == 0 and j % 2 == 0:
                row.append("+")
            elif i % 2 == 0:
                row.append("-" if wall((i // 2 - 1, c), (i // 2, c)) else " ")
            elif j % 2 == 0:
                row.append("|" if wall((r, j // 2 - 1), (r, j // 2)) else " ")
            else:
                row.append(numchar(clues[(r, c)]) if (r, c) in clues else " ")
        out.append("".join(row))
    return out


PLAN = [(6, 6, "easy"), (6, 6, "normal"), (7, 7, "easy"), (8, 8, "normal"), (8, 8, "hard"),
        (9, 9, "normal"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "normal"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        squares, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues),
                              answer_lines(n, m, squares, clues),
                              note=f"{len(clues)} numbers."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("SquareJam", "Square Jam", "SJ", "tools/gen/squarejam.py",
                    "SquareJam.walls"), puzzles)


if __name__ == "__main__":
    main()
