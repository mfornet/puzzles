"""LITS challenges: `python3 tools/gen/lits.py`.

A random solution first: tetrominoes placed one at a time at random, each touching the ones
before and keeping the rules, one for every five or six cells. Then the regions, grown at the
same time from the tetrominoes (a random region takes a random unshaded cell next to it, until
none is left), so that the puzzle has a solution. While it has several, one of them is kept
and a cell it leaves unshaded is moved to a neighbouring region, which rules out the solutions
shading that cell (see `make_unique`). The regions are the only clue.

The solver chooses one tetromino placement in every region. "All shaded cells connected" is
the same as "the regions are connected through the sides their tetrominoes share", which is
written as a flow between neighbouring regions. The final check (`count_solutions`) uses lazy
cuts instead, as `slitherlink.py` does: a solution whose shading falls apart is refused, and
every part it found is cut off (all of it shaded with none of its neighbours is forbidden).

Difficulty: every candidate is solved by a simple solver: each region keeps the list of its
possible tetrominoes, and the rules (known cells, the same shape on both sides of a border, no
2×2 block) remove possibilities until a fixed point, plus "try a cell, see if that fails at
once"; it guesses a tetromino in the region with the fewest left otherwise, and checks
connectedness only once everything is known. The score is the number of guesses (times 100)
plus the number of tries that failed. Several candidates are made for every size, and the
easiest, middle or hardest is kept for an easy, normal or hard puzzle.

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

BASE = {
    "L": [(0, 0), (1, 0), (2, 0), (2, 1)],
    "I": [(0, 0), (1, 0), (2, 0), (3, 0)],
    "T": [(0, 0), (0, 1), (0, 2), (1, 1)],
    "S": [(0, 1), (0, 2), (1, 0), (1, 1)],
}


def normalize(cells):
    r0 = min(r for r, _ in cells)
    c0 = min(c for _, c in cells)
    return frozenset((r - r0, c - c0) for r, c in cells)


def orientations():
    """Every tetromino but the O, turned and flipped: (shape, cells at the top left)."""
    out = []
    for t, cells in BASE.items():
        seen = set()
        for g in (lambda r, c: (r, c), lambda r, c: (r, -c), lambda r, c: (-r, c),
                  lambda r, c: (-r, -c), lambda r, c: (c, r), lambda r, c: (c, -r),
                  lambda r, c: (-c, r), lambda r, c: (-c, -r)):
            o = normalize([g(r, c) for r, c in cells])
            if o not in seen:
                seen.add(o)
                out.append((t, sorted(o)))
    return out


ORIENTATIONS = orientations()
assert len(ORIENTATIONS) == 18


def sides(n, r, c):
    return [(r + dr, c + dc) for dr, dc in DIRS if 0 <= r + dr < n and 0 <= c + dc < n]


def components(cells):
    cells = set(cells)
    out = []
    while cells:
        start = min(cells)
        cells.discard(start)
        comp, stack = {start}, [start]
        while stack:
            r, c = stack.pop()
            for dr, dc in DIRS:
                y = (r + dr, c + dc)
                if y in cells:
                    cells.discard(y)
                    comp.add(y)
                    stack.append(y)
        out.append(comp)
    return out


def placements(reg, g):
    """The tetrominoes (not O) inside region `g`: (shape, frozenset of cells)."""
    cells = {a for a in reg if reg[a] == g}
    out = []
    for t, o in ORIENTATIONS:
        for (r, c) in cells:
            # Anchor the first cell of the orientation on (r, c).
            dr, dc = r - o[0][0], c - o[0][1]
            p = frozenset((dr + x, dc + y) for x, y in o)
            if p <= cells:
                out.append((t, p))
    return out


# ---------------------------------------------------------------- regions

def random_shading(n, count, rng):
    """`count` tetrominoes (not O) placed one at a time, each touching the ones before, so that
    the rules hold: no 2×2 block, no two of the same shape sharing a side. A list of
    (shape, cells), or None when they do not fit."""
    tets = []
    on = {}
    for _ in range(count):
        cands = []
        for t, o in ORIENTATIONS:
            for r in range(n):
                for c in range(n):
                    p = [(r + x, c + y) for x, y in o]
                    if any(not (0 <= a < n and 0 <= b < n) or (a, b) in on for a, b in p):
                        continue
                    nb = {on[y] for a in p for y in sides(n, *a) if y in on}
                    if tets and not nb:
                        continue
                    if any(tets[k][0] == t for k in nb):
                        continue
                    cells = set(on) | set(p)
                    if any({(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)} <= cells
                           for a, b in p for a, b in ((a, b), (a - 1, b), (a, b - 1),
                                                      (a - 1, b - 1))):
                        continue
                    cands.append((t, p))
        if not cands:
            return None
        t, p = rng.choice(cands)
        for a in p:
            on[a] = len(tets)
        tets.append((t, p))
    return tets


def grow(n, tets, rng):
    """Regions grown at the same time from the tetrominoes, taking unshaded cells only:
    {cell: region index}."""
    reg = {a: i for i, (_, p) in enumerate(tets) for a in p}
    cells = {i: list(p) for i, (_, p) in enumerate(tets)}
    while len(reg) < n * n:
        # A random region (not a random cell: big regions would grow faster) takes a random
        # free cell next to it.
        i = rng.randrange(len(tets))
        free = [y for k in cells[i] for y in sides(n, *k) if y not in reg]
        if free:
            y = rng.choice(free)
            reg[y] = i
            cells[i].append(y)
    return reg


def base_model(n, reg):
    """Everything but connectedness: (model, cell variables, placements by region)."""
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"{r},{c}") for r in range(n) for c in range(n)}
    groups = sorted(set(reg.values()))
    pl = {}
    shape = {}
    cover = {a: [] for a in x}
    for g in groups:
        pl[g] = [(t, p, model.NewBoolVar("")) for t, p in placements(reg, g)]
        model.AddExactlyOne([v for _, _, v in pl[g]])
        for t, p, v in pl[g]:
            for a in p:
                cover[a].append(v)
        for t in BASE:
            shape[g, t] = model.NewBoolVar("")
            model.Add(shape[g, t] == sum(v for t2, _, v in pl[g] if t2 == t))
    for a in x:
        model.Add(x[a] == sum(cover[a]))
    # The same shape on both sides of a border is not allowed.
    for a in x:
        for b in sides(n, *a):
            if a < b and reg[a] != reg[b]:
                for t in BASE:
                    model.AddBoolOr([x[a].Not(), x[b].Not(), shape[reg[a], t].Not(),
                                     shape[reg[b], t].Not()])
    # No 2×2 block.
    for r in range(n - 1):
        for c in range(n - 1):
            model.Add(x[(r, c)] + x[(r + 1, c)] + x[(r, c + 1)] + x[(r + 1, c + 1)] <= 3)
    return model, x, pl


def flow_model(n, reg):
    """The whole rules: connectedness as a flow between regions whose tetrominoes touch."""
    model, x, pl = base_model(n, reg)
    groups = sorted(set(reg.values()))
    k = len(groups)
    touch = {}
    for a in x:
        for b in sides(n, *a):
            g, h = reg[a], reg[b]
            if g != h:
                y = model.NewBoolVar("")
                model.AddImplication(y, x[a])
                model.AddImplication(y, x[b])
                touch.setdefault((g, h), []).append(y)
    flow = {}
    for (g, h), ys in touch.items():
        e = model.NewBoolVar("")
        model.AddBoolOr(ys).OnlyEnforceIf(e)
        f = model.NewIntVar(0, k - 1, "")
        model.Add(f <= (k - 1) * e)
        flow[g, h] = f
    for g in groups:
        out = sum(f for (u, _), f in flow.items() if u == g)
        inn = sum(f for (_, v), f in flow.items() if v == g)
        model.Add(out - inn == (k - 1 if g == groups[0] else -1))
    return model, x


def solutions(n, reg, limit=5):
    """Up to `limit` solutions, as sets of shaded cells."""
    model, x = flow_model(n, reg)
    found = []
    while len(found) < limit:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1  # one worker: the same answer every run
        solver.parameters.max_time_in_seconds = 60
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            break
        assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        T = frozenset(a for a in x if solver.Value(x[a]))
        found.append(T)
        model.AddBoolOr([x[a].Not() if a in T else x[a] for a in x])
    return found


def piece(reg, a):
    """The cells that leave the region of `a` with it: `a`, and the parts of the rest of the
    region cut off from its biggest part. None if `a` is alone in its region."""
    rest = [b for b in reg if reg[b] == reg[a] and b != a]
    if not rest:
        return None
    parts = sorted(components(rest), key=lambda p: (len(p), min(p)))
    return frozenset({a}.union(*parts[:-1]))


def make_unique(n, rng):
    """Regions with exactly one solution, and that solution.

    A random solution first, and regions grown from its tetrominoes. Then, while there are
    several solutions: keep one, T, and move a cell that T leaves unshaded (with the parts of its
    region it would cut off, if they are unshaded in T too) to a neighbouring region. T stays a
    solution, and every solution shading that cell is ruled out. Of a few such moves, preferably
    of cells that other solutions shade, the one leaving the fewest solutions is made. No region
    grows beyond twice the mean size."""
    while True:
        count = round(n * n / rng.uniform(5.0, 6.5))
        cap = 2 * n * n // count
        tets = random_shading(n, count, rng)
        if tets is None:
            continue
        reg = grow(n, tets, rng)
        sols = solutions(n, reg)
        assert sols
        for _ in range(20 * n):
            if len(sols) == 1:
                return set(sols[0]), reg
            T = rng.choice(sols)
            moves = []
            for wanted in (set().union(*sols) - T, set(reg) - T):
                for a in sorted(wanted):
                    P = piece(reg, a)
                    if P is None or P & T:
                        continue
                    for g in sorted({reg[y] for y in sides(n, *a)} - {reg[a]}):
                        if sum(1 for b in reg if reg[b] == g) + len(P) <= cap:
                            moves.append((P, g))
                if moves:
                    break
            best = None
            for P, g in rng.sample(moves, min(4, len(moves))):
                old = {b: reg[b] for b in P}
                for b in P:
                    reg[b] = g
                left = solutions(n, reg)
                reg.update(old)
                if left and (best is None or len(left) < len(best[2])):
                    best = (P, g, left)
            if best is not None:
                P, g, sols = best
                for b in P:
                    reg[b] = g


def lazy_solutions(n, reg, limit=2):
    """The final check: `count_solutions` with connectedness as lazy cuts."""
    model, x, _ = base_model(n, reg)

    def reject(sol):
        on = {a for a in x if sol[x[a]]}
        parts = components(on)
        if len(parts) == 1:
            return False
        # Every region holds shaded cells, so a part that misses a region cannot be all the
        # shading: it may not be fully shaded with all its neighbours unshaded.
        for part in parts:
            nb = {y for a in part for y in sides(n, *a)} - part
            model.AddBoolOr([x[a].Not() for a in part] + [x[y] for y in nb])
        return True

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{a for a in x if s[x[a]]} for s in sols]


# ---------------------------------------------------------------- rating

class Stuck(Exception):
    pass


class TooHard(Exception):
    pass


GUESS_CAP = 2000


class Rater:
    def __init__(self, n, reg):
        self.n, self.reg = n, reg
        self.groups = sorted(set(reg.values()))
        self.cells = sorted(reg)
        self.pl = {g: placements(reg, g) for g in self.groups}
        self.blocks = [[(r, c), (r + 1, c), (r, c + 1), (r + 1, c + 1)]
                       for r in range(n - 1) for c in range(n - 1)]

    def propagate(self, st):
        """`st` = (cell values, placements left by region), updated to a fixed point."""
        val, dom = st
        n, reg = self.n, self.reg
        changed = True
        while changed:
            changed = False
            for g in self.groups:
                cells = [a for a in self.cells if reg[a] == g]
                on = {a for a in cells if val[a] == 1}
                off = {a for a in cells if val[a] == 0}
                left = [(t, p) for t, p in dom[g] if on <= p and not (p & off)]
                # The same shape may not touch a known shaded cell of a region whose shape is
                # known.
                ok = []
                for t, p in left:
                    bad = False
                    for a in p:
                        for b in sides(n, *a):
                            h = reg[b]
                            if h != g and val[b] == 1 and {t2 for t2, _ in dom[h]} == {t}:
                                bad = True
                    if not bad:
                        ok.append((t, p))
                if not ok:
                    raise Stuck
                if len(ok) != len(dom[g]):
                    dom[g] = ok
                    changed = True
                for a in cells:
                    if val[a] is None:
                        if all(a in p for _, p in ok):
                            val[a] = 1
                            changed = True
                        elif not any(a in p for _, p in ok):
                            val[a] = 0
                            changed = True
            for blk in self.blocks:
                ons = [a for a in blk if val[a] == 1]
                if len(ons) == 4:
                    raise Stuck
                if len(ons) == 3:
                    for a in blk:
                        if val[a] is None:
                            val[a] = 0
                            changed = True

    def copy(self, st):
        val, dom = st
        return dict(val), dict(dom)

    def rate(self):
        stats = {"guess": 0, "probe": 0}

        def probe(st):
            while True:
                self.propagate(st)
                progress = False
                for a in self.cells:
                    if st[0][a] is not None:
                        continue
                    for v in (1, 0):
                        trial = self.copy(st)
                        trial[0][a] = v
                        try:
                            self.propagate(trial)
                        except Stuck:
                            stats["probe"] += 1
                            st[0][a] = 1 - v
                            progress = True
                            break
                    if progress:
                        break
                if not progress:
                    return

        def search(st):
            try:
                probe(st)
            except Stuck:
                return 0
            open_ = [g for g in self.groups if len(st[1][g]) > 1]
            if not open_:
                on = [a for a in self.cells if st[0][a] == 1]
                return 1 if len(components(on)) == 1 else 0
            stats["guess"] += 1
            if stats["guess"] > GUESS_CAP:
                raise TooHard
            g = min(open_, key=lambda g: len(st[1][g]))
            total = 0
            for t, p in st[1][g]:
                trial = self.copy(st)
                trial[1][g] = [(t, p)]
                total += search(trial)
                if total >= 2:
                    break
            return total

        st = ({a: None for a in self.cells}, dict(self.pl))
        try:
            nsol = search(st)
        except TooHard:
            nsol = None  # given up: the score is then a lower bound
        return nsol, stats["guess"] * 100 + stats["probe"], stats["guess"], stats["probe"]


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
    return [" ".join("#" if (r, c) in S else "." for c in range(n)) for r in range(n)]


# (size, candidates, [difficulties]): the candidates of a size are sorted by score and the
# easiest, middle and hardest kept for "easy", "normal" and "hard".
PLAN = [(6, 8, ["easy", "normal", "hard"]), (8, 6, ["easy", "normal", "hard"]),
        (10, 6, ["easy", "normal", "normal", "hard"])]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, ncand, diffs in PLAN:
        cands = []
        for _ in range(ncand):
            S, reg = make_unique(n, rng)
            nsol, score, guesses, tries = Rater(n, reg).rate()
            assert nsol in (1, None)
            cands.append((score, guesses, tries, S, reg))
            print(" ", n, "candidate score", score, flush=True)
        cands.sort(key=lambda t: t[0])
        picks = {"easy": [cands[0]], "normal": [cands[len(cands) // 2 - 1],
                                                 cands[len(cands) // 2]], "hard": [cands[-1]]}
        for d in diffs:
            score, guesses, tries, S, reg = picks[d].pop(0)
            sols = lazy_solutions(n, reg)
            assert len(sols) == 1 and sols[0] == S
            names = letters(n, reg)
            how = (f"a simple solver gives up after {GUESS_CAP} guesses" if guesses > GUESS_CAP
                   else f"a simple solver needs {guesses} guess{'' if guesses == 1 else 'es'} and "
                        f"{tries} failed tr{'y' if tries == 1 else 'ies'}")
            puzzles.append(Puzzle(n, n, d, spec_lines(n, names), answer_lines(n, S),
                                  note=f"{len(set(reg.values()))} regions; {how}."))
            print(n, d, "regions", len(set(reg.values())), "score", score, flush=True)
    write_game(Game("LITS", "LITS", "LI", "tools/gen/lits.py", "LITS.shading"), puzzles)


if __name__ == "__main__":
    main()
