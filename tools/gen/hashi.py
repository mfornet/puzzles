"""Hashi challenges: `python3 tools/gen/hashi.py`.

A layout is grown from one island: a new island is put at the end of a new bridge (one or two
bridges) drawn straight from an island over free cells, never next to another island; then
some more bridges are added between islands that see each other over free cells, to make
cycles. The islands' numbers are the bridges at them. A layout is kept when its solution is the
only one, and when it fits its difficulty: an easy puzzle is solved by counting alone (for
every island, the bridges each of its neighbours must or may get, and no bridge crossing a
bridge known to be there), a hard one is not, and a normal one may be either.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def inside(n, m, k):
    return 0 <= k[0] < n and 0 <= k[1] < m


def between(a, b):
    """The cells strictly between a and b (same row or column)."""
    (r1, c1), (r2, c2) = a, b
    if r1 == r2:
        return [(r1, c) for c in range(min(c1, c2) + 1, max(c1, c2))]
    return [(r, c1) for r in range(min(r1, r2) + 1, max(r1, r2))]


def key(a, b):
    return (a, b) if a < b else (b, a)


def random_layout(n, m, rng, target, extra, double):
    """Islands and bridges {pair: 1 or 2}: see the module doc."""
    while True:
        start = (rng.randrange(n), rng.randrange(m))
        islands = {start}
        covered = set()  # cells under a bridge
        bridges = {}
        tries = 0
        while len(islands) < target and tries < 200 * target:
            tries += 1
            a = rng.choice(sorted(islands))
            dr, dc = rng.choice(DIRS)
            length = rng.randint(2, max(2, min(6, max(n, m) // 2 + 1)))
            b = (a[0] + dr * length, a[1] + dc * length)
            if not inside(n, m, b) or b in islands or b in covered:
                continue
            mid = between(a, b)
            if any(k in islands or k in covered for k in mid):
                continue
            if any((b[0] + er, b[1] + ec) in islands for er, ec in DIRS):
                continue
            islands.add(b)
            covered.update(mid)
            bridges[key(a, b)] = 2 if rng.random() < double else 1
        if len(islands) < target:
            continue
        pairs = candidate_pairs(n, m, islands)
        rng.shuffle(pairs)
        for p in pairs:
            if p in bridges or rng.random() >= extra:
                continue
            mid = between(*p)
            if any(k in covered for k in mid):
                continue
            covered.update(mid)
            bridges[p] = 2 if rng.random() < double else 1
        nums = {k: 0 for k in islands}
        for (a, b), v in bridges.items():
            nums[a] += v
            nums[b] += v
        return nums, bridges


def candidate_pairs(n, m, islands):
    """Pairs of islands in a row or a column with no island between them."""
    out = []
    for a in sorted(islands):
        for dr, dc in ((0, 1), (1, 0)):
            k = (a[0] + dr, a[1] + dc)
            while inside(n, m, k) and k not in islands:
                k = (k[0] + dr, k[1] + dc)
            if inside(n, m, k):
                out.append((a, k))
    return out


def crossings(pairs):
    """Pairs (p, q) of a horizontal and a vertical candidate whose bridges would cross."""
    cells = {}
    for p in pairs:
        for k in between(*p):
            cells.setdefault(k, []).append(p)
    out = []
    for ps in cells.values():
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                out.append((ps[i], ps[j]))
    return out


def solutions(n, m, nums, limit=2):
    pairs = candidate_pairs(n, m, set(nums))
    model = cp_model.CpModel()
    x = {p: model.NewIntVar(0, 2, str(p)) for p in pairs}
    b = {}
    for p in pairs:
        b[p] = model.NewBoolVar("")
        model.Add(x[p] <= 2 * b[p])
        model.Add(x[p] >= b[p])
    for p, q in crossings(pairs):
        model.Add(b[p] + b[q] <= 1)
    for k, v in nums.items():
        model.Add(sum(x[p] for p in pairs if k in p) == v)

    def reject(sol):
        adj = {k: [] for k in nums}
        for p in pairs:
            if sol[x[p]]:
                adj[p[0]].append(p[1])
                adj[p[1]].append(p[0])
        seen, comps = set(), []
        for s in nums:
            if s in seen:
                continue
            comp, stack = {s}, [s]
            seen.add(s)
            while stack:
                y = stack.pop()
                for z in adj[y]:
                    if z not in seen:
                        seen.add(z)
                        comp.add(z)
                        stack.append(z)
            comps.append(comp)
        if len(comps) == 1:
            return False
        # Every group of islands but all of them has a bridge leaving it.
        for comp in comps:
            model.AddBoolOr([b[p] for p in pairs if (p[0] in comp) != (p[1] in comp)])
        return True

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{p: s[x[p]] for p in pairs if s[x[p]]} for s in sols]


def solved_by_counting(n, m, nums):
    """Whether counting alone fixes every pair (see the module doc)."""
    pairs = candidate_pairs(n, m, set(nums))
    lo = {p: 0 for p in pairs}
    hi = {p: 2 for p in pairs}
    cross = crossings(pairs)
    at = {k: [p for p in pairs if k in p] for k in nums}
    changed = True
    while changed:
        changed = False
        for p, q in cross:
            for u, v in ((p, q), (q, p)):
                if lo[u] > 0 and hi[v] > 0:
                    hi[v] = 0
                    changed = True
        for k, v in nums.items():
            ps = at[k]
            for p in ps:
                others_hi = sum(hi[q] for q in ps if q != p)
                others_lo = sum(lo[q] for q in ps if q != p)
                nlo = max(lo[p], v - others_hi)
                nhi = min(hi[p], v - others_lo)
                if (nlo, nhi) != (lo[p], hi[p]):
                    lo[p], hi[p] = nlo, nhi
                    changed = True
    return all(lo[p] == hi[p] for p in pairs)


def make(n, m, difficulty, rng):
    target = round(n * m * {"easy": 0.2, "normal": 0.24, "hard": 0.27}[difficulty])
    extra = {"easy": 0.3, "normal": 0.4, "hard": 0.5}[difficulty]
    while True:
        nums, bridges = random_layout(n, m, rng, target, extra, 0.35)
        easy = solved_by_counting(n, m, nums)
        if (difficulty == "easy") != easy and difficulty != "normal":
            continue
        sols = solutions(n, m, nums)
        if len(sols) == 1:
            assert sols[0] == bridges
            return nums, bridges


def spec_lines(n, m, nums):
    return [" ".join(str(nums[(r, c)]) if (r, c) in nums else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, nums, bridges):
    g = [[" "] * (2 * m - 1) for _ in range(2 * n - 1)]
    for r in range(n):
        for c in range(m):
            g[2 * r][2 * c] = str(nums[(r, c)]) if (r, c) in nums else "."
    for (a, b), v in bridges.items():
        (r1, c1), (r2, c2) = a, b
        if r1 == r2:
            for x in range(2 * c1 + 1, 2 * c2):
                g[2 * r1][x] = "-" if v == 1 else "="
        else:
            for y in range(2 * r1 + 1, 2 * r2):
                g[y][2 * c1] = "|" if v == 1 else "H"
    return ["".join(row) for row in g]


PLAN = [(7, 7, "easy"), (7, 7, "easy"), (7, 7, "normal"), (7, 7, "hard"), (10, 10, "easy"),
        (10, 10, "normal"), (10, 10, "hard"), (13, 13, "normal"), (13, 13, "hard"),
        (13, 13, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        nums, bridges = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, nums),
                              answer_lines(n, m, nums, bridges),
                              note=f"{len(nums)} islands, {len(bridges)} bridged pairs."))
        print(n, m, d, len(nums), flush=True)
    write_game(Game("Hashi", "Hashi", "HA", "tools/gen/hashi.py", "Hashi.bridges"), puzzles)


if __name__ == "__main__":
    main()
