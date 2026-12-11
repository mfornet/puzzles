"""Norinori challenges: `python3 tools/gen/norinori.py`.

Random regions first, about five cells each, grown at the same time from random seed cells
(a random region takes a random free cell next to it, until none is left); they are grown
again until the puzzle has a solution. While it has several, one of them is kept and a cell it
leaves unshaded is moved to a neighbouring region, which rules out the solutions shading that
cell (see `make_unique`). The regions are the only clue.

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


# ---------------------------------------------------------------- regions

def components(cells):
    cells = set(cells)
    out = []
    while cells:
        start = cells.pop()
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


def grow(n, count, rng):
    """`count` regions grown at the same time from random seed cells: {cell: region index}."""
    seeds = rng.sample([(r, c) for r in range(n) for c in range(n)], count)
    reg = {s: i for i, s in enumerate(seeds)}
    cells = {i: [s] for i, s in enumerate(seeds)}
    while len(reg) < n * n:
        # A random region (not a random cell: big regions would grow faster) takes a random
        # free cell next to it.
        i = rng.randrange(count)
        free = [y for k in cells[i] for y in sides(n, *k) if y not in reg]
        if free:
            y = rng.choice(free)
            reg[y] = i
            cells[i].append(y)
    return reg


def solve_model(n, reg):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"{r},{c}") for r in range(n) for c in range(n)}
    for g in set(reg.values()):
        model.Add(sum(x[a] for a in x if reg[a] == g) == 2)
    for a in x:
        model.Add(sum(x[y] for y in sides(n, *a)) == 1).OnlyEnforceIf(x[a])
    return model, x


class _Collect(cp_model.CpSolverSolutionCallback):
    def __init__(self, x, limit):
        super().__init__()
        self.x, self.limit, self.sols = x, limit, []

    def on_solution_callback(self):
        self.sols.append(frozenset(a for a in self.x if self.Value(self.x[a])))
        if len(self.sols) >= self.limit:
            self.StopSearch()


def solutions(n, reg, limit=50):
    """Up to `limit` solutions, as sets of shaded cells."""
    model, x = solve_model(n, reg)
    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 60
    cb = _Collect(x, limit)
    st = solver.Solve(model, cb)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return cb.sols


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

    Random regions first (about five cells each), grown again until they have a solution. Then,
    while there are several solutions: keep one, T, and move a cell that T leaves unshaded (with
    the parts of its region it would cut off, if they are unshaded in T too) to a neighbouring
    region. T stays a solution, and every solution shading that cell is ruled out. Of a few such
    moves, preferably of cells that other solutions shade, the one leaving the fewest solutions
    is made. No region grows beyond twice the mean size."""
    while True:
        count = round(n * n / rng.uniform(4.5, 5.5))
        cap = 2 * n * n // count  # no region grows beyond twice the mean size
        reg = grow(n, count, rng)
        sols = solutions(n, reg)
        if not sols:
            continue
        for _ in range(40 * n):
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
            for P, g in rng.sample(moves, min(6, len(moves))):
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


# ---------------------------------------------------------------- rating

class Stuck(Exception):
    pass


class TooHard(Exception):
    pass


GUESS_CAP = 2000


def propagate(cons, val):
    """Counting rules `(cond, cells, lo, hi)` to a fixed point: the rule holds when the cell
    `cond` is shaded (always when `cond` is None). Raises Stuck on a contradiction."""
    changed = True
    while changed:
        changed = False
        for cond, cells, lo, hi in cons:
            if cond is not None and val[cond] == 0:
                continue
            on = sum(1 for a in cells if val[a] == 1)
            unk = [a for a in cells if val[a] is None]
            bad = on > hi or on + len(unk) < lo
            if cond is not None and val[cond] is None:
                if bad:
                    val[cond] = 0
                    changed = True
                continue
            if bad:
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
        a = min(([b for b in cs if val[b] is None] for cond, cs, _, _ in cons if cond is None),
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


def rating(n, reg):
    cells = [(r, c) for r in range(n) for c in range(n)]
    cons = []
    for g in sorted(set(reg.values())):
        cons.append((None, [a for a in cells if reg[a] == g], 2, 2))
    for a in cells:
        cons.append((a, sides(n, *a), 1, 1))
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
    return [" ".join("#" if (r, c) in S else "." for c in range(n)) for r in range(n)]


# (size, candidates, [difficulties]): the candidates of a size are sorted by score and the
# easiest, middle and hardest kept for "easy", "normal" and "hard".
PLAN = [(6, 8, ["easy", "normal"]), (8, 8, ["easy", "normal", "hard"]),
        (10, 6, ["easy", "normal", "hard"]), (12, 4, ["normal", "hard"])]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, ncand, diffs in PLAN:
        cands = []
        for _ in range(ncand):
            S, reg = make_unique(n, rng)
            nsol, score, guesses, tries = rating(n, reg)
            assert nsol in (1, None)
            cands.append((score, guesses, tries, S, reg))
            print(" ", n, "candidate score", score, flush=True)
        cands.sort(key=lambda t: t[0])
        picks = {"easy": cands[0], "normal": cands[len(cands) // 2], "hard": cands[-1]}
        for d in diffs:
            score, guesses, tries, S, reg = picks[d]
            model, x = solve_model(n, reg)
            sols = count_solutions(model, list(x.values()), 2)
            assert len(sols) == 1 and {a for a in x if sols[0][x[a]]} == S
            names = letters(n, reg)
            how = (f"a simple solver gives up after {GUESS_CAP} guesses" if guesses > GUESS_CAP
                   else f"a simple solver needs {guesses} guess{'' if guesses == 1 else 'es'} and "
                        f"{tries} failed tr{'y' if tries == 1 else 'ies'}")
            puzzles.append(Puzzle(n, n, d, spec_lines(n, names), answer_lines(n, S),
                                  note=f"{len(set(reg.values()))} regions; {how}."))
            print(n, d, "regions", len(set(reg.values())), "score", score, flush=True)
    write_game(Game("Norinori", "Norinori", "NR", "tools/gen/norinori.py", "Norinori.shading"),
               puzzles)


if __name__ == "__main__":
    main()
