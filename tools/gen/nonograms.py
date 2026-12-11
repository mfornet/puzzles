"""Nonograms challenges: `python3 tools/gen/nonograms.py`.

As on the site, every row and column clue is given. A picture is random noise of random
density, smoothed a few times (a cell takes the colour of the majority of its 3×3 block) to
look like shapes; it is kept when its clues have only that solution (CP-SAT, each line an
automaton over its cells). The difficulty is rated by a line solver: it sweeps the rows and
columns, each time fixing the cells that are the same in every placement of the line's runs
that agrees with what is known, until nothing changes. For each size a pool of unique pictures
is rated by (not solved by lines alone, sweeps needed): easy puzzles come from the low end of
the pool, hard ones from the top (not solved by lines alone when there is one), normal ones from
the middle.
"""

import os
import random
import sys
from functools import lru_cache

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def runs(line):
    out, n = [], 0
    for v in line:
        if v:
            n += 1
        elif n:
            out.append(n)
            n = 0
    if n:
        out.append(n)
    return out


def clues(g):
    R, C = len(g), len(g[0])
    return [runs(g[r]) for r in range(R)], [runs([g[r][c] for r in range(R)]) for c in range(C)]


def automaton(clue):
    """A deterministic automaton (start 0, transitions, finals) accepting the 0/1 lines whose
    runs of 1s are `clue`."""
    toks = []
    for i, a in enumerate(clue):
        if i:
            toks.append(0)
        toks += [1] * a
    M = len(toks)
    tr = []
    for j in range(M + 1):
        if j == 0 or j == M or toks[j - 1] == 0:
            tr.append((j, 0, j))  # extra empty cells
        if j < M:
            tr.append((j, toks[j], j + 1))
    return 0, tr, [M]


def solutions(R, C, rc, cc, limit=2):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"x{r}_{c}") for r in range(R) for c in range(C)}
    for r in range(R):
        s, tr, fin = automaton(rc[r])
        model.AddAutomaton([x[(r, c)] for c in range(C)], s, fin, tr)
    for c in range(C):
        s, tr, fin = automaton(cc[c])
        model.AddAutomaton([x[(r, c)] for r in range(R)], s, fin, tr)
    sols = count_solutions(model, list(x.values()), limit)
    return [[[s[x[(r, c)]] for c in range(C)] for r in range(R)] for s in sols]


def line_solve(cells, clue):
    """The cells (None, 0 or 1) with those fixed that agree in all placements; None if none."""
    n, k = len(cells), len(clue)

    @lru_cache(None)
    def ok(i, j):
        if i >= n:
            return j == k
        if cells[i] != 1 and ok(i + 1, j):
            return True
        return j < k and fits(i, j) and ok(min(i + clue[j] + 1, n), j + 1)

    def fits(i, j):
        e = i + clue[j]
        return e <= n and all(cells[t] != 0 for t in range(i, e)) and (e == n or cells[e] != 1)

    if not ok(0, 0):
        return None
    can = [set() for _ in range(n)]
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        i, j = stack.pop()
        if i >= n:
            continue
        nxt = []
        if cells[i] != 1 and ok(i + 1, j):
            can[i].add(0)
            nxt.append((i + 1, j))
        if j < k and fits(i, j) and ok(min(i + clue[j] + 1, n), j + 1):
            e = i + clue[j]
            for t in range(i, e):
                can[t].add(1)
            if e < n:
                can[e].add(0)
            nxt.append((min(e + 1, n), j + 1))
        for s in nxt:
            if s not in seen:
                seen.add(s)
                stack.append(s)
    return [next(iter(s)) if len(s) == 1 else None for s in can]


def rate(R, C, rc, cc):
    """(solved by lines alone, sweeps) of the line solver."""
    g = [[None] * C for _ in range(R)]
    sweeps = 0
    changed = True
    while changed:
        changed = False
        sweeps += 1
        for r in range(R):
            new = line_solve(g[r], rc[r])
            if new != g[r]:
                g[r] = new
                changed = True
        for c in range(C):
            new = line_solve([g[r][c] for r in range(R)], cc[c])
            for r in range(R):
                if g[r][c] != new[r]:
                    g[r][c] = new[r]
                    changed = True
    return all(v is not None for row in g for v in row), sweeps


def picture(R, C, rng):
    p = rng.uniform(0.4, 0.65)
    g = [[int(rng.random() < p) for _ in range(C)] for _ in range(R)]
    for _ in range(rng.choice([0, 1, 1, 2])):
        h = [[0] * C for _ in range(R)]
        for r in range(R):
            for c in range(C):
                block = [g[a][b] for a in range(r - 1, r + 2) for b in range(c - 1, c + 2)
                         if 0 <= a < R and 0 <= b < C]
                h[r][c] = int(2 * sum(block) > len(block)) if 2 * sum(block) != len(block) \
                    else g[r][c]
        g = h
    return g


def pool(n, rng, size):
    out = []
    while len(out) < size:
        g = picture(n, n, rng)
        if sum(map(sum, g)) == 0:
            continue
        rc, cc = clues(g)
        if len(solutions(n, n, rc, cc)) != 1:
            continue
        lines, sweeps = rate(n, n, rc, cc)
        out.append(((not lines, sweeps), g))
    out.sort(key=lambda t: t[0])
    return out


def pick(cands, difficulty):
    i = {"easy": 0, "normal": len(cands) // 2, "hard": len(cands) - 1}[difficulty]
    return cands.pop(i)


def fmt(clue):
    return " ".join("0123456789abcdef"[v] for v in clue) if clue else "0"


def lines_of(n, g, rc, cc, show):
    rows = [" ".join(("#" if g[r][c] else ".") if show else "." for c in range(n)) + "  " +
            fmt(rc[r]) for r in range(n)]
    cols = [c or [0] for c in cc]
    depth = max(len(c) for c in cols)
    below = [" ".join("0123456789abcdef"[c[t]] if t < len(c) else " " for c in cols)
             for t in range(depth)]
    return rows + [""] + below


PLAN = [(5, "easy"), (5, "normal"), (5, "hard"), (10, "easy"), (10, "normal"), (10, "hard"),
        (15, "easy"), (15, "normal"), (15, "hard"), (15, "hard")]


def main():
    rng = random.Random(9157)
    puzzles = []
    pools = {}
    for n, d in PLAN:
        if n not in pools:
            pools[n] = pool(n, rng, 80)
        (stuck, sweeps), g = pick(pools[n], d)
        rc, cc = clues(g)
        sols = solutions(n, n, rc, cc)
        assert len(sols) == 1 and sols[0] == g
        numbers = sum(len(c) for c in rc + cc)
        how = ("the line solver alone does not finish it" if stuck else
               f"the line solver finishes it in {sweeps} sweeps")
        puzzles.append(Puzzle(n, n, d, lines_of(n, g, rc, cc, False), lines_of(n, g, rc, cc, True),
                              note=f"{numbers} numbers in the clues; {how}."))
        print(n, d, numbers, stuck, sweeps, flush=True)
    write_game(Game("Nonograms", "Nonograms", "NO", "tools/gen/nonograms.py", "Nonograms.shade"),
               puzzles)


if __name__ == "__main__":
    main()
