"""Shakashaka challenges: `python3 tools/gen/shakashaka.py`.

A cell is black (`"B"`), empty (`0`) or holds a triangle with its right angle at corner `1` top
left, `2` top right, `3` bottom right, `4` bottom left. The rectangle rule is the local rule of
`Puzzles/Shakashaka/Basic.lean` (at every grid point, the runs of white 45° sectors have length
2 or 4, or all 8 are white); `rect_areas` checks it directly instead (every white area, made of
quarter-cells, fills its bounding box, along the grid or turned by 45°), and `python3
tools/gen/shakashaka.py --check` compares the two on many grids.

A puzzle: the solver (one worker, so that it is repeatable) builds a full grid, the black cells
too, for a random objective (a cost per black cell, a random value per triangle). The black
cells get all their numbers; if another solution exists, one cell where the two differ must
then have a black cell among itself and its neighbours, the grid is built again (keeping the
black cells), and so on until the numbers have one solution. The numbers are then removed in
random order while the solution stays unique: all the way for hard puzzles, down to a share
for easier ones (the black cells stay).
"""

import itertools
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

CHARS = ".◤◥◢◣"


def nbrs(r, c):
    return ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1))


# --- The local rule (as in Lean) ----------------------------------------------------------

def sectors(t, q):
    """Whether the two sectors of a cell holding t at its corner q are white (clockwise)."""
    if t is None or t == "B":
        return (False, False)
    nxt, prv = q % 4 + 1, (q + 2) % 4 + 1
    return (t != q and t != nxt, t != q and t != prv)


def corner_ok(w):
    if all(w):
        return True
    for k in range(8):
        if w[k] and not w[(k - 1) % 8]:
            length = 0
            while w[(k + length) % 8]:
                length += 1
            if length not in (2, 4):
                return False
    return True


ALLOWED = [w for w in itertools.product([0, 1], repeat=8) if corner_ok(w)]


def local_ok(g, n, m):
    def at(r, c):
        return g.get((r, c)) if 0 <= r < n and 0 <= c < m else None
    return all(corner_ok(sectors(at(i, j), 1) + sectors(at(i, j - 1), 2) +
                         sectors(at(i - 1, j - 1), 3) + sectors(at(i - 1, j), 4))
               for i in range(n + 1) for j in range(m + 1))


# --- The rule checked directly --------------------------------------------------------------

BLACK_QUARTERS = {"B": "NESW", 0: "", 1: "NW", 2: "NE", 3: "ES", 4: "SW"}


def rect_areas(g, n, m):
    """Whether every white area is a rectangle. A cell is cut into 4 quarters (triangles from
    its centre to its sides N, E, S, W); an area is a group of white quarters joined through
    shared segments, and it is a rectangle if its area is that of its bounding box, either
    along the grid or along the diagonals."""
    white = {(r, c, q) for r in range(n) for c in range(m) for q in "NESW"
             if q not in BLACK_QUARTERS[g[(r, c)]]}

    def links(x):
        r, c, q = x
        i = "NESW".index(q)
        dr, dc, q2 = {"N": (-1, 0, "S"), "S": (1, 0, "N"), "E": (0, 1, "W"), "W": (0, -1, "E")}[q]
        out = [(r, c, "NESW"[(i + 1) % 4]), (r, c, "NESW"[(i - 1) % 4]), (r + dr, c + dc, q2)]
        return [y for y in out if y in white]

    def corners(r, c, q):
        side = {"N": [(c, r), (c + 1, r)], "E": [(c + 1, r), (c + 1, r + 1)],
                "S": [(c + 1, r + 1), (c, r + 1)], "W": [(c, r + 1), (c, r)]}[q]
        return side + [(Fraction(2 * c + 1, 2), Fraction(2 * r + 1, 2))]

    seen = set()
    for start in sorted(white):
        if start in seen:
            continue
        comp, stack = {start}, [start]
        seen.add(start)
        while stack:
            for y in links(stack.pop()):
                if y not in seen:
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        area = Fraction(len(comp), 4)
        pts = [p for x in comp for p in corners(*x)]
        xs, ys = [p[0] for p in pts], [p[1] for p in pts]
        us, vs = [x + y for x, y in pts], [x - y for x, y in pts]
        box = (max(xs) - min(xs)) * (max(ys) - min(ys))
        box45 = (max(us) - min(us)) * (max(vs) - min(vs)) / 2
        if area != box and area != box45:
            return False
    return True


# --- The solver -----------------------------------------------------------------------------

def build(n, m, black=None, clues=None):
    """A model of the grid: with `black` given, the black cells are fixed (and numbered by
    `clues`); else every cell may be black. Returns the model and its one-hot variables
    e[(r, c, t)]."""
    model = cp_model.CpModel()
    e = {}
    zero = model.NewConstant(0)
    for r in range(n):
        for c in range(m):
            if black is not None and (r, c) in black:
                continue
            ts = list(range(5)) if black is not None else ["B", 0, 1, 2, 3, 4]
            vs = [model.NewBoolVar(f"e{r}_{c}_{t}") for t in ts]
            model.AddExactlyOne(vs)
            for t, v in zip(ts, vs):
                e[(r, c, t)] = v

    def sec(r, c, q):
        if (r, c, 0) not in e:
            return zero, zero
        nxt, prv = q % 4 + 1, (q + 2) % 4 + 1
        isb = e.get((r, c, "B"), 0)
        a, b = model.NewBoolVar(""), model.NewBoolVar("")
        model.Add(a == 1 - isb - e[(r, c, q)] - e[(r, c, nxt)])
        model.Add(b == 1 - isb - e[(r, c, q)] - e[(r, c, prv)])
        return a, b

    for i in range(n + 1):
        for j in range(m + 1):
            w = [*sec(i, j, 1), *sec(i, j - 1, 2), *sec(i - 1, j - 1, 3), *sec(i - 1, j, 4)]
            model.AddAllowedAssignments(w, ALLOWED)
    for (r, c), k in (clues or {}).items():
        model.Add(sum(1 - e[(a, b, 0)] for a, b in nbrs(r, c) if (a, b, 0) in e) == k)
    return model, e


def solve_one(model, limit):
    """Solve with one worker and a deterministic time limit, so that the result repeats."""
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 7
    solver.parameters.max_deterministic_time = limit
    st = solver.Solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return solver
    if st == cp_model.INFEASIBLE:
        return None
    raise RuntimeError("solver gave up")


def grid_of(solver, e, black=()):
    g = {(r, c): t for (r, c, t), v in e.items() if solver.Value(v)}
    for b in black:
        g[b] = "B"
    return g


def numbers(g, black):
    return {b: sum(g.get(x) not in (None, "B", 0) for x in nbrs(*b)) for b in black}


def solutions(n, m, black, clues, limit=2):
    model, e = build(n, m, black, clues)
    sols = count_solutions(model, list(e.values()), limit)
    return [{(r, c): t for (r, c, t), v in e.items() if s[v]} | {b: "B" for b in black}
            for s in sols]


def full_grid(n, m, rng, black_share):
    weights = {(r, c): (rng.randint(0, 10), [rng.randint(-3, 2) for _ in range(4)])
               for r in range(n) for c in range(m)}
    forced, black, prev = [], set(), None
    while True:
        model, e = build(n, m)
        for (r, c) in black:
            model.Add(e[(r, c, "B")] == 1)
        for x in forced:
            model.AddBoolOr([e[(r, c, "B")] for r, c in (x,) + nbrs(*x) if (r, c, "B") in e])
        model.Add(sum(v for (r, c, t), v in e.items() if t == "B") >= int(black_share * n * m))
        obj = []
        for (r, c), (wb, wt) in weights.items():
            obj.append(-(12 + wb) * e[(r, c, "B")])
            obj += [wt[t - 1] * e[(r, c, t)] for t in range(1, 5)]
        model.Maximize(sum(obj))
        if prev:
            for (r, c), t in prev.items():
                model.AddHint(e[(r, c, t)], 1)
        g = grid_of(solve_one(model, 5.0), e)
        prev = g
        black = {k for k, t in g.items() if t == "B"}
        clues = numbers(g, black)
        # Another solution, found by one worker (repeatable)?
        model2, e2 = build(n, m, black, clues)
        model2.AddBoolOr([e2[(r, c, g[(r, c)])].Not() for (r, c) in g if (r, c) not in black])
        s2 = solve_one(model2, 60.0)
        if s2 is None:
            return g, black
        g2 = grid_of(s2, e2, black)
        forced.append(rng.choice(sorted(k for k in g if g[k] != g2[k])))


def make(n, m, difficulty, rng):
    g, black = full_grid(n, m, rng, 0.12)
    assert local_ok(g, n, m) and rect_areas(g, n, m)
    clues = numbers(g, black)
    keep = {"easy": 0.7, "normal": 0.45, "hard": 0.0}[difficulty]
    total = len(clues)
    order = sorted(clues)
    rng.shuffle(order)
    for k in order:
        if len(clues) <= keep * total:
            break
        trial = dict(clues)
        del trial[k]
        if len(solutions(n, m, black, trial)) == 1:
            clues = trial
    sols = solutions(n, m, black, clues)
    assert len(sols) == 1 and sols[0] == g
    return g, black, clues


def spec_lines(n, m, black, clues):
    return [" ".join(str(clues[(r, c)]) if (r, c) in clues else "#" if (r, c) in black else "."
                     for c in range(m)) for r in range(n)]


def answer_lines(n, m, g, clues):
    return [" ".join(str(clues[(r, c)]) if (r, c) in clues else "#" if g[(r, c)] == "B"
                     else CHARS[g[(r, c)]] for c in range(m)) for r in range(n)]


def check(count):
    """Compare the local rule with the direct check: every grid of at most 6 cells, then
    `count` random grids, and every grid one or two cells away from generated solutions."""
    vals = ["B", 0, 1, 2, 3, 4]
    total = valid = 0
    for n, m in [(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 2), (1, 4), (4, 1), (1, 5), (5, 1),
                 (2, 3), (3, 2), (1, 6), (6, 1)]:
        for cells in itertools.product(vals, repeat=n * m):
            g = {(r, c): cells[r * m + c] for r in range(n) for c in range(m)}
            a = rect_areas(g, n, m)
            assert a == local_ok(g, n, m), (n, m, g)
            total += 1
            valid += a
    rng = random.Random(1)
    for _ in range(count):
        n, m = rng.randint(2, 6), rng.randint(2, 6)
        pb, pt = rng.random() * 0.4, rng.random() * 0.5
        g = {(r, c): "B" if rng.random() < pb else rng.randint(1, 4) if rng.random() < pt else 0
             for r in range(n) for c in range(m)}
        a = rect_areas(g, n, m)
        assert a == local_ok(g, n, m), (n, m, g)
        total += 1
        valid += a
    for seed in range(6):
        n = m = 7
        g, _ = full_grid(n, m, random.Random(seed), 0.12)
        for _ in range(3000):
            h = dict(g)
            for _ in range(rng.randint(1, 2)):
                h[(rng.randrange(n), rng.randrange(m))] = rng.choice(vals)
            a = rect_areas(h, n, m)
            assert a == local_ok(h, n, m), (n, m, h)
            total += 1
            valid += a
    print(f"local rule = direct check on {total} grids ({valid} valid)")


PLAN = [(5, 5, "easy"), (5, 5, "normal"), (5, 5, "hard"), (7, 7, "easy"), (7, 7, "normal"),
        (7, 7, "hard"), (10, 10, "easy"), (10, 10, "normal"), (10, 10, "hard"),
        (10, 10, "hard")]


def main():
    if "--check" in sys.argv:
        check(100000)
        return
    rng = random.Random(2026)
    puzzles = []
    for n, m, diff in PLAN:
        g, black, clues = make(n, m, diff, rng)
        puzzles.append(Puzzle(n, m, diff, spec_lines(n, m, black, clues),
                              answer_lines(n, m, g, clues),
                              note=f"{len(black)} black cells, {len(clues)} numbers."))
        print(n, m, diff, len(black), len(clues), flush=True)
    write_game(Game("Shakashaka", "Shakashaka", "SH", "tools/gen/shakashaka.py",
                    "Shakashaka.triangles"), puzzles)


if __name__ == "__main__":
    main()
