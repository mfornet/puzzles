"""Star Battle challenges: `python3 tools/gen/starbattle.py`.

A random solution first: `k` stars in every row and column, no two touching (a random
depth-first search, row by row). Then the regions: one region grown from every star at the
same time (random side neighbours added one at a time); for `k > 1` neighbouring regions are
then merged `k` at a time, so that the regions are as many as the rows. While the solver finds a
second solution, a cell that holds a star in that solution but not in ours is moved to a
neighbouring region (keeping its old region connected); this rules that solution out and keeps
ours. The regions are the only clue.

Difficulty: every candidate is solved by a simple solver (counting rules propagated to a fixed
point, plus "try a cell, see if that fails at once"; otherwise it guesses a cell of the rule
with the fewest unknown cells, and gives up after `GUESS_CAP` guesses); its score is the number
of guesses it needs (times 100) plus the number of tries that failed. Several candidates are
made for every size, and the easiest, middle or hardest is kept for an easy, normal or hard
puzzle.

The picture of a puzzle has one letter per region (`a`–`z`, then `A`–`Z`).
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def sides(n, r, c):
    return [(r + dr, c + dc) for dr, dc in DIRS if 0 <= r + dr < n and 0 <= c + dc < n]


# ---------------------------------------------------------------- the solution and regions

def random_stars(n, k, rng):
    """`k` stars per row and column, none touching, by a random depth-first search."""
    rows = []
    colcount = [0] * n

    def choices(prev):
        out = []

        def rec(start, chosen):
            if len(chosen) == k:
                out.append(list(chosen))
                return
            for c in range(start, n):
                if chosen and c <= chosen[-1] + 1:
                    continue
                if colcount[c] >= k or any(abs(c - p) <= 1 for p in prev):
                    continue
                chosen.append(c)
                rec(c + 1, chosen)
                chosen.pop()
        rec(0, [])
        rng.shuffle(out)
        return out

    budget = [20000]

    def go(r):
        if r == n:
            return all(x == k for x in colcount)
        budget[0] -= 1
        if budget[0] < 0:
            return False
        left = n - r
        # A column cannot have stars in two neighbouring rows.
        if any(k - x > (left + 1) // 2 for x in colcount):
            return False
        for ch in choices(rows[-1] if rows else []):
            for c in ch:
                colcount[c] += 1
            rows.append(ch)
            if go(r + 1):
                return True
            rows.pop()
            for c in ch:
                colcount[c] -= 1
        return False

    while True:
        rows.clear()
        colcount[:] = [0] * n
        budget[0] = 20000
        if go(0):
            return {(r, c) for r in range(n) for c in rows[r]}


def connected(cells):
    cells = set(cells)
    if not cells:
        return True
    start = next(iter(cells))
    seen, stack = {start}, [start]
    while stack:
        r, c = stack.pop()
        for dr, dc in DIRS:
            y = (r + dr, c + dc)
            if y in cells and y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(cells)


def grow(n, seeds, rng):
    """Regions grown at the same time from the seed cells: {cell: region index}."""
    reg = {s: i for i, s in enumerate(seeds)}
    while len(reg) < n * n:
        k = rng.choice(list(reg))
        r, c = k
        y = rng.choice(sides(n, r, c))
        if y not in reg:
            reg[y] = reg[k]
    return reg


def merge(n, reg, groups, k, rng):
    """Merge the `groups` regions `k` at a time into neighbouring groups, or None."""
    if k == 1:
        return reg
    nb = {i: set() for i in range(groups)}
    for (r, c), i in reg.items():
        for y in sides(n, r, c):
            if reg[y] != i:
                nb[i].add(reg[y])
    free = set(range(groups))
    new = {}
    count = 0
    while free:
        # The free region with the fewest free neighbours goes first.
        i = min(free, key=lambda i: (len(nb[i] & free), rng.random()))
        group = {i}
        free.discard(i)
        while len(group) < k:
            cand = sorted(set().union(*(nb[j] for j in group)) & free)
            if not cand:
                return None
            j = rng.choice(cand)
            group.add(j)
            free.discard(j)
        for j in group:
            new[j] = count
        count += 1
    return {cell: new[i] for cell, i in reg.items()}


def solve_model(n, k, reg):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"{r},{c}") for r in range(n) for c in range(n)}
    for i in range(n):
        model.Add(sum(x[(i, c)] for c in range(n)) == k)
        model.Add(sum(x[(r, i)] for r in range(n)) == k)
    for g in set(reg.values()):
        model.Add(sum(x[a] for a in x if reg[a] == g) == k)
    for r in range(n - 1):
        for c in range(n - 1):
            model.Add(x[(r, c)] + x[(r + 1, c)] + x[(r, c + 1)] + x[(r + 1, c + 1)] <= 1)
    return model, x


def other_solution(n, k, reg, S):
    model, x = solve_model(n, k, reg)
    model.Add(sum(x[a] for a in S) <= len(S) - 1)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1  # one worker: the same answer every run
    solver.parameters.max_time_in_seconds = 60
    st = solver.Solve(model)
    if st == cp_model.INFEASIBLE:
        return None
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return {a for a in x if solver.Value(x[a])}


def make_unique(n, k, rng):
    while True:
        S = random_stars(n, k, rng)
        seeds = sorted(S)
        rng.shuffle(seeds)
        reg = merge(n, grow(n, seeds, rng), len(seeds), k, rng)
        if reg is None:
            continue
        for _ in range(60 * n):
            T = other_solution(n, k, reg, S)
            if T is None:
                return S, reg
            moves = []
            for a in sorted(T - S):
                cells = [b for b in reg if reg[b] == reg[a]]
                if not connected([b for b in cells if b != a]):
                    continue
                for y in sides(n, *a):
                    if reg[y] != reg[a]:
                        moves.append((a, reg[y]))
            if not moves:
                break
            a, g = rng.choice(moves)
            reg[a] = g


# ---------------------------------------------------------------- rating

class Stuck(Exception):
    pass


class TooHard(Exception):
    pass


GUESS_CAP = 2000


def propagate(cons, val):
    """Counting rules `(cells, lo, hi)` to a fixed point; raises Stuck on a contradiction."""
    changed = True
    while changed:
        changed = False
        for cells, lo, hi in cons:
            on = sum(1 for a in cells if val[a] == 1)
            unk = [a for a in cells if val[a] is None]
            if on > hi or on + len(unk) < lo:
                raise Stuck
            if unk and on == hi:
                for a in unk:
                    val[a] = 0
                changed = True
            elif unk and on + len(unk) == lo:
                for a in unk:
                    val[a] = 1
                changed = True


def rate(cons, cells):
    """(number of solutions up to 2, or None when it gives up after `GUESS_CAP` guesses;
    score; guesses; failed tries) for the simple solver."""
    stats = {"guess": 0, "probe": 0}

    def probe(val):
        while True:
            propagate(cons, val)
            progress = False
            for a in cells:
                if val[a] is not None:
                    continue
                for v in (1, 0):
                    trial = dict(val)
                    trial[a] = v
                    try:
                        propagate(cons, trial)
                    except Stuck:
                        stats["probe"] += 1
                        val[a] = 1 - v
                        progress = True
                        break
                if progress:
                    break
            if not progress:
                return

    def search(val):
        try:
            probe(val)
        except Stuck:
            return 0
        unk = [a for a in cells if val[a] is None]
        if not unk:
            return 1
        stats["guess"] += 1
        if stats["guess"] > GUESS_CAP:
            raise TooHard
        # Guess a cell of the rule with the fewest unknown cells.
        a = min(([b for b in cs if val[b] is None] for cs, _, _ in cons),
                key=lambda l: (len(l) == 0, len(l)))[0]
        total = 0
        for v in (1, 0):
            trial = dict(val)
            trial[a] = v
            total += search(trial)
            if total >= 2:
                break
        return total

    try:
        nsol = search({a: None for a in cells})
    except TooHard:
        nsol = None  # given up: the score is then a lower bound
    return nsol, stats["guess"] * 100 + stats["probe"], stats["guess"], stats["probe"]


def rating(n, k, reg):
    cells = [(r, c) for r in range(n) for c in range(n)]
    cons = []
    for i in range(n):
        cons.append(([(i, c) for c in range(n)], k, k))
        cons.append(([(r, i) for r in range(n)], k, k))
    for g in sorted(set(reg.values())):
        cons.append(([a for a in cells if reg[a] == g], k, k))
    for r in range(n - 1):
        for c in range(n - 1):
            cons.append(([(r, c), (r + 1, c), (r, c + 1), (r + 1, c + 1)], 0, 1))
    return rate(cons, cells)


# ---------------------------------------------------------------- output

def letters(n, reg):
    """Rename the regions by first appearance, so the picture reads `a`, `b`, … from the top."""
    names = {}
    for r in range(n):
        for c in range(n):
            names.setdefault(reg[(r, c)], LETTERS[len(names)])
    return {a: names[g] for a, g in reg.items()}


def spec_lines(n, names):
    return [" ".join(names[(r, c)] for c in range(n)) for r in range(n)]


def answer_lines(n, S):
    return [" ".join("*" if (r, c) in S else "." for c in range(n)) for r in range(n)]


# (size, stars, candidates, [difficulties]): the candidates of a size are sorted by score and
# the easiest, middle and hardest kept for "easy", "normal" and "hard".
PLAN = [(5, 1, 6, ["easy", "hard"]), (6, 1, 8, ["easy", "normal", "hard"]),
        (8, 1, 8, ["easy", "normal", "hard"]), (10, 2, 6, ["normal", "hard"])]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, k, ncand, diffs in PLAN:
        cands = []
        for _ in range(ncand):
            S, reg = make_unique(n, k, rng)
            nsol, score, guesses, tries = rating(n, k, reg)
            assert nsol in (1, None)
            cands.append((score, guesses, tries, S, reg))
            print(" ", n, k, "candidate score", score, flush=True)
        cands.sort(key=lambda t: t[0])
        picks = {"easy": cands[0], "normal": cands[len(cands) // 2], "hard": cands[-1]}
        for d in diffs:
            score, guesses, tries, S, reg = picks[d]
            model, x = solve_model(n, k, reg)
            sols = count_solutions(model, list(x.values()), 2)
            assert len(sols) == 1 and {a for a in x if sols[0][x[a]]} == S
            names = letters(n, reg)
            how = (f"a simple solver gives up after {GUESS_CAP} guesses" if guesses > GUESS_CAP
                   else f"a simple solver needs {guesses} guess{'' if guesses == 1 else 'es'} and "
                        f"{tries} failed tr{'y' if tries == 1 else 'ies'}")
            puzzles.append(Puzzle(
                n, n, d, spec_lines(n, names), answer_lines(n, S),
                note=f"{n} regions, {k} star{'s' if k > 1 else ''} in every row, column and "
                     f"region; {how}.",
                spec_type=f"StarBattle.Spec {n} {n} {k}"))
            print(n, k, d, "score", score, flush=True)
    write_game(Game("StarBattle", "Star Battle", "SB", "tools/gen/starbattle.py",
                    "StarBattle.stars", spec_type=lambda p: p.spec_type), puzzles)


if __name__ == "__main__":
    main()
