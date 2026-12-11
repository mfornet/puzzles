"""Kakurasu challenges: `python3 tools/gen/kakurasu.py`.

As on the site, every row and column clue is given. A puzzle is a random shading (of random
density), kept when its clues have only that solution. The difficulty is rated by a simple
solver: each row and column keeps the shadings of its cells that make its sum, and the lines
filter each other (a cell shaded, or unshaded, in all of a line's shadings is so in the crossing
line), until nothing changes; then it guesses a row's shading and goes on. For each size a few
dozen unique puzzles are rated by (guesses, filtering rounds): an easy puzzle is the least of
them, a hard one the greatest, a normal one the median.
"""

import os
import random
import sys

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def clues(n, g):
    rc = [sum(c + 1 for c in range(n) if g[r][c]) for r in range(n)]
    cc = [sum(r + 1 for r in range(n) if g[r][c]) for c in range(n)]
    return rc, cc


def rate(n, rc, cc, limit=2):
    """(solutions found, up to `limit`; guesses; filtering rounds) of the simple solver."""
    bysum = {}
    for m in range(1 << n):
        bysum.setdefault(sum(i + 1 for i in range(n) if m >> i & 1), []).append(m)
    rows = [list(bysum.get(rc[r], [])) for r in range(n)]
    cols = [list(bysum.get(cc[c], [])) for c in range(n)]
    stats = {"guesses": 0, "rounds": 0}
    sols = []

    def filt(lines, cross, i):
        """Filter the crossing lines by the cells line `i` of `lines` decides."""
        changed = False
        a, o = ~0, 0
        for m in lines[i]:
            a &= m
            o |= m
        for j in range(n):
            bit = 1 << i
            if a >> j & 1:
                new = [m for m in cross[j] if m & bit]
            elif not o >> j & 1:
                new = [m for m in cross[j] if not m & bit]
            else:
                continue
            if len(new) != len(cross[j]):
                cross[j] = new
                changed = True
        return changed

    def prop(rows, cols, count):
        changed = True
        while changed:
            if count:
                stats["rounds"] += 1
            changed = False
            for i in range(n):
                if not rows[i]:
                    return False
                changed |= filt(rows, cols, i)
            for i in range(n):
                if not cols[i]:
                    return False
                changed |= filt(cols, rows, i)
        return all(rows) and all(cols)

    def go(rows, cols, count):
        if len(sols) >= limit or not prop(rows, cols, count):
            return
        if all(len(x) == 1 for x in rows):
            sols.append(tuple(x[0] for x in rows))
            return
        stats["guesses"] += 1
        r = min((r for r in range(n) if len(rows[r]) > 1), key=lambda r: len(rows[r]))
        for m in rows[r]:
            nr = [list(x) for x in rows]
            nr[r] = [m]
            go(nr, [list(x) for x in cols], False)

    go(rows, cols, True)
    return len(sols), stats["guesses"], stats["rounds"]


def solutions(n, rc, cc, limit=2):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"x{r}_{c}") for r in range(n) for c in range(n)}
    for r in range(n):
        model.Add(sum((c + 1) * x[(r, c)] for c in range(n)) == rc[r])
    for c in range(n):
        model.Add(sum((r + 1) * x[(r, c)] for r in range(n)) == cc[c])
    sols = count_solutions(model, list(x.values()), limit)
    return [[[s[x[(r, c)]] for c in range(n)] for r in range(n)] for s in sols]


def candidates(n, rng, count=40):
    out = []
    while len(out) < count:
        p = rng.uniform(0.35, 0.65)
        g = [[int(rng.random() < p) for _ in range(n)] for _ in range(n)]
        rc, cc = clues(n, g)
        k, guesses, rounds = rate(n, rc, cc)
        if k == 1:
            out.append(((guesses, rounds), g))
    out.sort(key=lambda t: t[0])
    return out


def pick(cands, difficulty):
    i = {"easy": 0, "normal": len(cands) // 2, "hard": len(cands) - 1}[difficulty]
    return cands[i]


def spec_lines(n, rc, cc):
    return ["".join("  ." for _ in range(n)) + f"{rc[r]:3d}" for r in range(n)] + \
           ["".join(f"{v:3d}" for v in cc)]


def answer_lines(n, g, rc, cc):
    return ["".join("  #" if g[r][c] else "  ." for c in range(n)) + f"{rc[r]:3d}"
            for r in range(n)] + ["".join(f"{v:3d}" for v in cc)]


PLAN = [(4, "easy"), (5, "easy"), (6, "easy"), (6, "normal"), (7, "normal"), (7, "hard"),
        (8, "normal"), (8, "hard"), (9, "normal"), (9, "hard")]


def main():
    rng = random.Random(7031)
    puzzles = []
    for n, d in PLAN:
        (guesses, rounds), g = pick(candidates(n, rng), d)
        rc, cc = clues(n, g)
        sols = solutions(n, rc, cc)
        assert len(sols) == 1 and sols[0] == g
        how = (f"the simple solver needs {guesses} guess{'es' if guesses != 1 else ''}"
               if guesses else f"the simple solver needs no guess ({rounds} rounds of filtering)")
        puzzles.append(Puzzle(n, n, d, spec_lines(n, rc, cc), answer_lines(n, g, rc, cc),
                              note=f"All {2 * n} clues; {how}."))
        print(n, d, guesses, rounds, flush=True)
    write_game(Game("Kakurasu", "Kakurasu", "KS", "tools/gen/kakurasu.py", "Kakurasu.shade"),
               puzzles)


if __name__ == "__main__":
    main()
