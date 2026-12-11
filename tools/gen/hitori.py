"""Hitori challenges: `python3 tools/gen/hitori.py`.

A solution is a random shading (no two shaded cells side by side, the unshaded cells
connected) over a random Latin square: the unshaded cells keep their numbers, which are then
all different in every row and column. Every shaded cell gets a number repeating an unshaded
one of its row or column. While a solver finds a second solution, a shaded cell that is
unshaded in that solution is renumbered to clash with it.

Every cell holds a number, so nothing is removed: the difficulty is graded by how much of the
solution simple deductions find (a cell between two equal numbers is unshaded; a shaded cell's
neighbours are unshaded; an unshaded cell's repeats are shaded; a cell whose shading would cut
the unshaded cells apart is unshaded; ...). Of several candidates, easy puzzles take the one
these deductions solve furthest, normal ones (of 4) and hard ones (of 16) the one they solve
least: the hard ones need trial and error.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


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


def latin(n, rng):
    """A random Latin square: each row a random perfect matching of columns to unused symbols."""
    used = [set() for _ in range(n)]  # symbols used in each column
    rows = []
    for _ in range(n):
        match = {}  # symbol -> column

        def augment(c, seen):
            syms = [v for v in range(1, n + 1) if v not in used[c]]
            rng.shuffle(syms)
            for v in syms:
                if v in seen:
                    continue
                seen.add(v)
                if v not in match or augment(match[v], seen):
                    match[v] = c
                    return True
            return False

        cols = list(range(n))
        rng.shuffle(cols)
        for c in cols:
            assert augment(c, set())
        row = [0] * n
        for v, c in match.items():
            row[c] = v
            used[c].add(v)
        rows.append(row)
    return rows


def random_shading(n, rng, density):
    S = set()
    order = [(r, c) for r in range(n) for c in range(n)]
    rng.shuffle(order)
    for k in order:
        if len(S) >= density * n * n:
            break
        if any(y in S for y in nbrs(n, n, k)):
            continue
        rest = [x for x in order if x not in S and x != k]
        if connected(rest, n, n):
            S.add(k)
    return S


def solutions(n, nums, limit=2):
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(n)]
    x = {k: model.NewBoolVar(str(k)) for k in cells}
    for a in cells:
        for b in cells:
            if a < b and (a[0] == b[0] or a[1] == b[1]) and nums[a] == nums[b]:
                model.AddBoolOr([x[a], x[b]])
            if a < b and b in nbrs(n, n, a):
                model.AddBoolOr([x[a].Not(), x[b].Not()])

    def reject(sol):
        white = [k for k in cells if not sol[x[k]]]
        comps = components(white, n, n)
        if len(comps) <= 1:
            return False
        for C in comps:
            B = {y for c in C for y in nbrs(n, n, c) if y not in C}
            rest = [k for k in cells if k not in C and k not in B]
            c0 = next(iter(C))
            # With B shaded and c0 unshaded, c0's group lies in C: all else is shaded.
            model.AddBoolAnd([x[v] for v in rest]).OnlyEnforceIf([x[b] for b in B] + [x[c0].Not()])
        return True

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{k for k in cells if s[x[k]]} for s in sols]


class Contradiction(Exception):
    pass


def propagate(n, nums, peers, state):
    """Apply the simple deductions to `state` (cell -> shaded?) until nothing changes."""
    cells = list(nums)

    def set_(k, v):
        if k in state:
            if state[k] != v:
                raise Contradiction
            return False
        state[k] = v
        return True

    changed = True
    while changed:
        changed = False
        for a in cells:
            if state.get(a) is True:
                for y in nbrs(n, n, a):
                    changed |= set_(y, False)
            elif state.get(a) is False:
                for b in peers[a]:
                    changed |= set_(b, True)
        if not connected([k for k in cells if state.get(k) is not True], n, n):
            raise Contradiction
        if changed:
            continue
        for a in cells:
            if a in state:
                continue
            open_ = [k for k in cells if state.get(k) is not True and k != a]
            if not connected(open_, n, n):
                changed |= set_(a, False)
    return state


def deduced(n, nums):
    """How many cells the simple deductions decide, then also with one-step trials (a value
    leading the simple deductions to a contradiction is ruled out)."""
    cells = list(nums)
    peers = {a: [b for b in cells if b != a and (a[0] == b[0] or a[1] == b[1])
                 and nums[a] == nums[b]] for a in cells}
    state = {a: False for a in cells if not peers[a]}
    # Two equal numbers side by side: one is shaded, so the other copies in the line are.
    for a in cells:
        for b in peers[a]:
            if b in nbrs(n, n, a):
                for c in peers[a]:
                    if c != b and (c[0] == a[0] == b[0] or c[1] == a[1] == b[1]):
                        state[c] = True
    # A cell between two equal numbers is unshaded.
    for (r, c) in cells:
        for dr, dc in ((0, 1), (1, 0)):
            p, q = (r - dr, c - dc), (r + dr, c + dc)
            if p in nums and q in nums and nums[p] == nums[q]:
                state[(r, c)] = False
    state = propagate(n, nums, peers, state)
    plain = len(state)
    changed = True
    while changed and len(state) < len(cells):
        changed = False
        for a in cells:
            if a in state:
                continue
            for v in (True, False):
                try:
                    propagate(n, nums, peers, dict(state) | {a: v})
                except Contradiction:
                    state[a] = not v
                    state = propagate(n, nums, peers, state)
                    changed = True
                    break
    return plain, len(state)


def make(n, difficulty, rng):
    tries = {"easy": 6, "normal": 4, "hard": 16}[difficulty]
    cands = []
    while len(cands) < tries:
        L = latin(n, rng)
        S = random_shading(n, rng, rng.uniform(0.26, 0.32))
        nums = {(r, c): L[r][c] for r in range(n) for c in range(n)}
        white = {k: nums[k] for k in nums if k not in S}
        for (r, c) in S:
            opts = [white[k] for k in white if k[0] == r or k[1] == c]
            nums[(r, c)] = rng.choice(opts)
        ok = False
        for _ in range(60):
            sols = solutions(n, nums)
            if len(sols) == 1:
                ok = True
                break
            other = next(s for s in sols if s != S)
            # A cell shaded here but not there: make it repeat a number unshaded there.
            ks = sorted(S - other)
            if not ks:
                break
            k = rng.choice(ks)
            r, c = k
            opts = [nums[y] for y in nums if y != k and (y[0] == r or y[1] == c)
                    and y not in other and y not in S]
            opts2 = [nums[y] for y in nums if y != k and (y[0] == r or y[1] == c)
                     and y not in other]
            nums[k] = rng.choice(opts or opts2)
        if not ok:
            continue
        sols = solutions(n, nums)
        assert len(sols) == 1 and sols[0] == S
        cands.append((deduced(n, nums), S, nums))
    cands.sort(key=lambda t: t[0])
    pick = {"easy": cands[-1], "normal": cands[0], "hard": cands[0]}[difficulty]
    return pick


def ch(v):
    return str(v) if v < 10 else chr(ord("a") + v - 10)


def spec_lines(n, nums):
    return [" ".join(ch(nums[(r, c)]) for c in range(n)) for r in range(n)]


def answer_lines(n, nums, S):
    return [" ".join("#" if (r, c) in S else ch(nums[(r, c)]) for c in range(n))
            for r in range(n)]


PLAN = [(5, "easy"), (6, "easy"), (7, "easy"), (7, "normal"), (8, "normal"), (9, "normal"),
        (10, "hard"), (11, "hard"), (12, "hard"), (12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, d in PLAN:
        score, S, nums = make(n, d, rng)
        puzzles.append(Puzzle(n, n, d, spec_lines(n, nums), answer_lines(n, nums, S),
                              note=f"{len(S)} shaded cells."))
        print(n, d, len(S), f"{score} of {n * n} deduced", flush=True)
    write_game(Game("Hitori", "Hitori", "HI", "tools/gen/hitori.py", "Hitori.shade"), puzzles)


if __name__ == "__main__":
    main()
