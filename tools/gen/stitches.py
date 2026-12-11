"""Stitches challenges: `python3 tools/gen/stitches.py`.

The blocks grow at once from random seed cells, one random free neighbour at a time, until they
cover the grid (blocks too small for their stitches are refused; when the blocks cannot be
stitched, the block with the fewest holes for the stitches it needs is merged into a neighbour,
a few times). The stitches are a solution of the block rules alone, picked by the solver (one
thread, random weights to maximize, so that the same stitches come back every run); the row and
column numbers count their holes. A layout is kept when its stitches are the only ones the
numbers allow, and when it fits its difficulty: an easy puzzle is solved by simple counting
(see `solved_by_counting`), a hard one is not, a normal one may be either.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]
LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def random_blocks(n, m, k, rng, min_size):
    while True:
        cells = [(r, c) for r in range(n) for c in range(m)]
        seeds = rng.sample(cells, k)
        block = {s: i for i, s in enumerate(seeds)}
        size = [1] * k
        while len(block) < n * m:
            front = {}
            for (r, c), b in block.items():
                for dr, dc in DIRS:
                    k2 = (r + dr, c + dc)
                    if 0 <= k2[0] < n and 0 <= k2[1] < m and k2 not in block:
                        front.setdefault(b, set()).add(k2)
            # Grow a block that can grow, the smaller of two random ones.
            growing = sorted(front)
            i = min(rng.sample(growing, min(2, len(growing))), key=lambda t: size[t])
            cell = rng.choice(sorted(front[i]))
            block[cell] = i
            size[i] += 1
        if min(size) >= min_size:
            return block


def merge_tightest(n, m, block, per, rng):
    """Merge the block with the fewest holes for the stitches it needs into a random neighbour,
    renumbering the blocks from 0."""
    nbrs, size = {}, {}
    for k, b in block.items():
        size[b] = size.get(b, 0) + 1
    for a, b in pairs(n, m, block):
        nbrs.setdefault(block[a], set()).add(block[b])
        nbrs.setdefault(block[b], set()).add(block[a])
    worst = max(sorted(nbrs), key=lambda b: (per * len(nbrs[b]) / size[b], rng.random()))
    into = rng.choice(sorted(nbrs[worst]))
    merged = {k: (into if b == worst else b) for k, b in block.items()}
    names = {b: i for i, b in enumerate(sorted(set(merged.values())))}
    return {k: names[b] for k, b in merged.items()}


def pairs(n, m, block):
    """The side neighbours (a, b), a before b, in different blocks."""
    out = []
    for r in range(n):
        for c in range(m):
            for dr, dc in ((0, 1), (1, 0)):
                b = (r + dr, c + dc)
                if b[0] < n and b[1] < m and block[b] != block[(r, c)]:
                    out.append(((r, c), b))
    return out


def block_pairs(n, m, block):
    return sorted({tuple(sorted((block[a], block[b]))) for a, b in pairs(n, m, block)})


def base_model(n, m, block, per):
    model = cp_model.CpModel()
    ps = pairs(n, m, block)
    x = {p: model.NewBoolVar(str(p)) for p in ps}
    at = {}
    for p in ps:
        for k in p:
            at.setdefault(k, []).append(x[p])
    for vs in at.values():
        model.Add(sum(vs) <= 1)
    for bp in block_pairs(n, m, block):
        model.Add(sum(x[p] for p in ps if tuple(sorted((block[p[0]], block[p[1]]))) == bp)
                  == per)
    return model, x, at


def random_stitches(n, m, block, per, rng):
    model, x, _ = base_model(n, m, block, per)
    model.Maximize(sum(rng.randrange(100) * v for v in x.values()))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 1
    solver.parameters.max_time_in_seconds = 20
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return {p for p in x if solver.Value(x[p])}


def counts(n, m, S):
    rows, cols = [0] * n, [0] * m
    for p in S:
        for (r, c) in p:
            rows[r] += 1
            cols[c] += 1
    return rows, cols


def solutions(n, m, block, per, rows, cols, limit=2):
    model, x, _ = base_model(n, m, block, per)
    for r in range(n):
        model.Add(sum(x[p] for p in x for k in p if k[0] == r) == rows[r])
    for c in range(m):
        model.Add(sum(x[p] for p in x for k in p if k[1] == c) == cols[c])
    sols = count_solutions(model, list(x.values()), limit)
    return [{p for p in x if s[x[p]]} for s in sols]


def solved_by_counting(n, m, block, per, rows, cols):
    """Whether the stitches follow from the counts alone, line by line: a block pair, a row or a
    column with as many possible stitches (holes) as it needs takes them all, and one that has
    all it needs takes no more; a hole used by a stitch is not used by another."""
    ps = pairs(n, m, block)
    val = {p: None for p in ps}
    groups = []  # (pairs, weight per pair, total)
    for bp in block_pairs(n, m, block):
        groups.append(([p for p in ps if tuple(sorted((block[p[0]], block[p[1]]))) == bp],
                       per))
    for r in range(n):
        groups.append(([p for p in ps for k in p if k[0] == r], rows[r]))
    for c in range(m):
        groups.append(([p for p in ps for k in p if k[1] == c], cols[c]))
    at = {}
    for p in ps:
        for k in p:
            at.setdefault(k, []).append(p)
    changed = True
    while changed:
        changed = False
        for k, qs in at.items():
            if any(val[q] == 1 for q in qs):
                for q in qs:
                    if val[q] is None:
                        val[q] = 0
                        changed = True
        for g, total in groups:
            on = sum(1 for p in g if val[p] == 1)
            free = [p for p in g if val[p] is None]
            if on == total:
                for p in free:
                    if val[p] is None:
                        val[p] = 0
                        changed = True
            elif on + len(free) == total:
                for p in free:
                    if val[p] is None:
                        val[p] = 1
                        changed = True
    return all(v is not None for v in val.values())


def make(n, m, per, difficulty, rng):
    size = {1: 5, 2: 7}[per]
    k = round(n * m / size)
    while True:
        block = random_blocks(n, m, k, rng, 3 if per == 1 else 4)
        S = random_stitches(n, m, block, per, rng)
        # Blocks that cannot be stitched: merge the tightest block into a neighbour, a few times.
        for _ in range(k // 3):
            if S is not None:
                break
            block = merge_tightest(n, m, block, per, rng)
            S = random_stitches(n, m, block, per, rng)
        if S is None:
            continue
        rows, cols = counts(n, m, S)
        easy = solved_by_counting(n, m, block, per, rows, cols)
        if difficulty != "normal" and easy != (difficulty == "easy"):
            continue
        sols = solutions(n, m, block, per, rows, cols)
        if len(sols) == 1:
            assert sols[0] == S
            return block, S, rows, cols


def num(v):
    return str(v) if v < 10 else LETTERS[v - 10]


def spec_lines(n, m, block, rows, cols):
    out = [" ".join(LETTERS[block[(r, c)]] for c in range(m)) + " " + num(rows[r])
           for r in range(n)]
    out.append(" ".join(num(v) for v in cols))
    return out


def answer_lines(n, m, block, S, rows, cols):
    g = {k: LETTERS[block[k]] for k in block}
    # The stitches are drawn as arrows pointing at the other end.
    for a, b in S:
        if a[0] == b[0]:
            g[a], g[b] = ">", "<"
        else:
            g[a], g[b] = "v", "^"
    out = [" ".join(g[(r, c)] for c in range(m)) + " " + num(rows[r]) for r in range(n)]
    out.append(" ".join(num(v) for v in cols))
    return out


PLAN = [(5, 5, 1, "easy"), (5, 5, 1, "normal"), (5, 5, 1, "hard"), (7, 7, 1, "easy"),
        (7, 7, 1, "normal"), (7, 7, 1, "hard"), (7, 7, 2, "normal"), (10, 10, 1, "normal"),
        (10, 10, 1, "hard"), (10, 10, 2, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, per, d in PLAN:
        block, S, rows, cols = make(n, m, per, d, rng)
        nb = len(set(block.values()))
        puzzles.append(Puzzle(
            n, m, d, spec_lines(n, m, block, rows, cols),
            answer_lines(n, m, block, S, rows, cols),
            note=f"{nb} blocks, {per} stitch{'es' if per > 1 else ''} between neighbouring "
                 f"blocks, {len(S)} stitches.",
            spec_type=str(per)))
        print(n, m, per, d, nb, len(S), flush=True)
    write_game(Game("Stitches", "Stitches", "ST", "tools/gen/stitches.py", "Stitches.stitches",
                    spec_type=lambda p: f"Stitches.Spec {p.rows} {p.cols} {p.spec_type}"),
               puzzles)


if __name__ == "__main__":
    main()
