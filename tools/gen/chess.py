"""Chess puzzles (Chess Ranger, Solo Chess, Chess Melee): `python3 tools/gen/chess.py`.

A position is built backwards from its last piece: again and again a piece on the board is
moved back to a square from which it captures where it stands, and a new piece (the one it
captured) is put there, following the rules of the variant (in Solo Chess no piece moves more
than twice and the king is the last piece; in Chess Melee the colours take turns, white first).
The position is kept when an exhaustive search of all capture sequences finds this one only.
No pawn stands on its first or last rank, and no pawn reaches its last rank in the solution
(there is no promotion, see `Puzzles/Chess/Basic.lean`).
"""

import random
import sys
import os
from functools import lru_cache

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game  # noqa: E402

# How likely each kind of captured piece is, and how many of a kind one colour may have.
WEIGHT = {"P": 4, "N": 2, "B": 2, "R": 2, "Q": 1, "K": 1}
CAP = {"P": 8, "N": 2, "B": 2, "R": 2, "Q": 1, "K": 1}


def clear(board, a, b):
    """The squares strictly between `a` and `b` (on a line) are empty."""
    dx = (b[0] > a[0]) - (b[0] < a[0])
    dy = (b[1] > a[1]) - (b[1] < a[1])
    x, y = a[0] + dx, a[1] + dy
    while (x, y) != b:
        if (x, y) in board:
            return False
        x, y = x + dx, y + dy
    return True


def can_capture(board, kind, white, a, b):
    dx, dy = abs(a[0] - b[0]), abs(a[1] - b[1])
    line = (dx == 0) != (dy == 0)
    diag = dx == dy and dx != 0
    if kind == "K":
        return max(dx, dy) == 1
    if kind == "Q":
        return (line or diag) and clear(board, a, b)
    if kind == "R":
        return line and clear(board, a, b)
    if kind == "B":
        return diag and clear(board, a, b)
    if kind == "N":
        return {dx, dy} == {1, 2}
    if kind == "P":
        return dx == 1 and b[1] - a[1] == (1 if white else -1)
    raise ValueError(kind)


def legal_moves(variant, board, i):
    """The captures allowed as move `i` in `board` ({square: (kind, white, moves made)})."""
    out = []
    for a, (k, w, n) in board.items():
        if variant == "solo" and n >= 2:
            continue
        if variant == "melee" and w != (i % 2 == 0):
            continue
        for b, (k2, w2, _) in board.items():
            if a == b:
                continue
            if variant == "solo" and k2 == "K":
                continue
            if variant == "melee" and w2 == w:
                continue
            if can_capture(board, k, w, a, b):
                out.append((a, b))
    return out


def play(board, m):
    a, b = m
    nb = dict(board)
    k, w, n = nb.pop(a)
    nb[b] = (k, w, n + 1)
    return nb


def count_solutions(variant, board, limit=2):
    """The number of capture sequences that solve `board`, up to `limit`."""
    @lru_cache(maxsize=None)
    def go(key, i):
        bd = dict(key)
        if len(bd) == 1:
            (k, _, _), = bd.values()
            return 1 if variant != "solo" or k == "K" else 0
        total = 0
        for m in legal_moves(variant, bd, i):
            total += go(frozenset(play(bd, m).items()), i + 1)
            if total >= limit:
                return limit
        return total
    return go(frozenset(board.items()), 0)


def ok_pawn(kind, white, sq):
    return kind != "P" or 1 <= sq[1] <= 6


def counts(board, white):
    c = {}
    for k, w, _ in board.values():
        if w == white:
            c[k] = c.get(k, 0) + 1
    return c


def build(variant, pieces, rng):
    """A position with a solution in `pieces - 1` captures, built backwards, and its
    solution; or None when stuck."""
    moves = pieces - 1
    squares = [(x, y) for x in range(8) for y in range(8)]
    last_white = variant != "melee" or (moves - 1) % 2 == 0
    if variant == "solo":
        kind = "K"
    else:
        kind = rng.choices(list(WEIGHT), [WEIGHT[k] for k in WEIGHT])[0]
    sq = rng.choice([q for q in squares if ok_pawn(kind, last_white, q)])
    # Pieces with the number of moves they make from here on (counted backwards).
    board = {sq: (kind, last_white, 0)}
    sol = []
    for i in range(moves - 1, -1, -1):
        options = []
        for t, (k, w, n) in board.items():
            if variant == "solo" and n >= 2:
                continue
            if variant == "melee" and w != (i % 2 == 0):
                continue
            if k == "P" and t[1] == (7 if w else 0):
                continue  # no pawn reaches its last rank
            rest = {q: v for q, v in board.items() if q != t}
            for s in squares:
                if s in board or not ok_pawn(k, w, s):
                    continue
                if can_capture(rest, k, w, s, t):
                    options.append((t, s))
        if not options:
            return None
        t, s = rng.choice(sorted(options))
        k, w, n = board.pop(t)
        board[s] = (k, w, n + 1)
        vw = (not w) if variant == "melee" else True
        have = counts(board, vw)
        kinds = [x for x in WEIGHT if have.get(x, 0) < CAP[x] and ok_pawn(x, vw, t)
                 and not (variant == "solo" and x == "K")]
        if not kinds:
            return None
        vk = rng.choices(kinds, [WEIGHT[x] for x in kinds])[0]
        board[t] = (vk, vw, 0)
        sol.append((s, t))
    sol.reverse()
    start = {q: (k, w, 0) for q, (k, w, _) in board.items()}
    return start, sol


def make(variant, pieces, rng):
    tries = 0
    while True:
        tries += 1
        r = build(variant, pieces, rng)
        if r is None:
            continue
        start, sol = r
        if count_solutions(variant, start) == 1:
            return start, sol, tries


def name(q):
    return "abcdefgh"[q[0]] + str(q[1] + 1)


def spec_lines(variant, board):
    out = [variant]
    for y in range(7, -1, -1):
        row = []
        for x in range(8):
            if (x, y) in board:
                k, w, _ = board[(x, y)]
                row.append(k if w else k.lower())
            else:
                row.append(".")
        out.append(" ".join(row) + f" {y + 1}")
    out.append("a b c d e f g h")
    return out


TITLE = {"ranger": "Chess Ranger", "solo": "Solo Chess", "melee": "Chess Melee"}

PLAN = [("ranger", 4, "easy"), ("solo", 5, "easy"), ("melee", 5, "easy"),
        ("ranger", 6, "normal"), ("solo", 7, "normal"), ("melee", 7, "normal"),
        ("ranger", 8, "hard"), ("solo", 9, "hard"), ("melee", 10, "hard"),
        ("ranger", 10, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for variant, pieces, d in PLAN:
        start, sol, tries = make(variant, pieces, rng)
        rules = {"ranger": "any piece captures any piece, kings included",
                 "solo": "every piece moves at most twice, the king is never captured and is "
                         "the last piece",
                 "melee": "white moves first, the colours take turns and capture only the "
                          "other colour"}[variant]
        puzzles.append(Puzzle(
            8, 8, d, spec_lines(variant, start), [f"{name(a)}x{name(b)}" for a, b in sol],
            note=f"{TITLE[variant]} ({rules}): {pieces} pieces, {pieces - 1} captures.",
            spec_type=str(pieces - 1)))
        print(variant, pieces, d, "tries", tries, flush=True)
    write_game(Game("Chess", "Chess puzzles", "CH", "tools/gen/chess.py", "Chess.captures",
                    spec_type=lambda p: f"Chess.Spec {p.spec_type}"), puzzles)


if __name__ == "__main__":
    main()
