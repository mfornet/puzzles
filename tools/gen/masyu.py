"""Masyu challenges: `python3 tools/gen/masyu.py`.

A loop through the cell centres is the boundary of a region of the squares between cell
centres, changed one square at a time by simulated annealing so that it visits many cells and
has few turns next to turns and few long straight runs (see `score`). Every cell of the loop
that may hold a circle gets one: a white circle where the loop goes straight and turns in a
cell next to it on the loop, a black one where it turns and goes straight in both cells next
to it. (A loop whose circles do not fix it is dropped.) The circles are then removed in random
order while the solution stays unique, down to a minimal set; easier puzzles get back some of
the removed circles (60% more for easy, 25% more for normal).
"""

import math
import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

# A link ('h', r, c) joins cell (r, c) to (r, c + 1); ('v', r, c) joins (r, c) to (r + 1, c).


def ends(e):
    k, i, j = e
    return ((i, j), (i, j + 1)) if k == "h" else ((i, j), (i + 1, j))


def edges_of(R):
    """Boundary of a region R of squares; square (r, c) has corners cells (r, c) … (r+1, c+1)."""
    E = set()
    for (r, c) in R:
        for e, other in ((("h", r, c), (r - 1, c)), (("h", r + 1, c), (r + 1, c)),
                         (("v", r, c), (r, c - 1)), (("v", r, c + 1), (r, c + 1))):
            if other not in R:
                E.add(e)
    return E


def components(E):
    adj = {}
    for e in E:
        a, b = ends(e)
        adj.setdefault(a, []).append((b, e))
        adj.setdefault(b, []).append((a, e))
    seen, comps = set(), []
    for start in adj:
        if start in seen:
            continue
        stack, comp = [start], set()
        seen.add(start)
        while stack:
            x = stack.pop()
            for y, e in adj[x]:
                comp.add(e)
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        comps.append(comp)
    return comps, adj


def is_loop(E):
    comps, adj = components(E)
    return len(comps) == 1 and all(len(v) == 2 for v in adj.values())


def score(E):
    """How Masyu-like the loop E is: the cells it visits, less its turns next to turns (which
    no circle can pin) and its straight cells between straight cells (likewise)."""
    cells = {}
    for e in E:
        for k in ends(e):
            cells.setdefault(k, []).append(e[0])
    turn = {k for k, ks in cells.items() if ks[0] != ks[1]}
    adj = sum(1 for e in E if all(k in turn for k in ends(e)))
    long_ = 0
    for (r, c), ks in cells.items():
        if (r, c) in turn:
            continue
        nb = [(r, c - 1), (r, c + 1)] if ks[0] == "h" else [(r - 1, c), (r + 1, c)]
        if all(k not in turn for k in nb):
            long_ += 1
    return len(cells) - 2 * adj - long_


def random_loop(n, m, rng):
    """A random loop through the centres of an n × m grid of cells: the boundary of a region of
    the squares between cell centres, changed one square at a time (only while its boundary is
    one loop) by simulated annealing towards a high `score`."""
    sn, sm = n - 1, m - 1
    R = {(rng.randrange(sn), rng.randrange(sm))}
    E = edges_of(R)
    s = score(E)
    iters = 400 * n
    for it in range(iters):
        t = 2.0 * (1 - it / iters) + 0.05
        k = (rng.randrange(sn), rng.randrange(sm))
        R2 = R ^ {k}
        if not R2:
            continue
        E2 = edges_of(R2)
        if not is_loop(E2):
            continue
        s2 = score(E2)
        if s2 >= s or rng.random() < math.exp((s2 - s) / t):
            R, E, s = R2, E2, s2
    return E


def all_links(n, m):
    return [("h", i, j) for i in range(n) for j in range(m - 1)] + \
           [("v", i, j) for i in range(n - 1) for j in range(m)]


def dirs(r, c):
    """The links right, left, down, up of cell (r, c) (some may be off the grid)."""
    return ("h", r, c), ("h", r, c - 1), ("v", r, c), ("v", r - 1, c)


def circles_of(n, m, E):
    """Every circle that the loop E allows, as {cell: 'W' or 'B'}."""
    def has(e):
        return e in E

    def straight(r, c):
        R, L, D, U = map(has, dirs(r, c))
        return (L and R) or (U and D)

    def turns(r, c):
        return sum(map(has, dirs(r, c))) == 2 and not straight(r, c)

    out = {}
    for r in range(n):
        for c in range(m):
            R, L, D, U = map(has, dirs(r, c))
            if L and R and (turns(r, c - 1) or turns(r, c + 1)):
                out[(r, c)] = "W"
            elif U and D and (turns(r - 1, c) or turns(r + 1, c)):
                out[(r, c)] = "W"
            elif turns(r, c) and (not R or has(("h", r, c + 1))) and \
                    (not L or has(("h", r, c - 2))) and (not D or has(("v", r + 1, c))) and \
                    (not U or has(("v", r - 2, c))):
                out[(r, c)] = "B"
    return out


def solutions(n, m, circles, limit=2):
    model = cp_model.CpModel()
    x = {e: model.NewBoolVar(str(e)) for e in all_links(n, m)}

    def lit(e):
        return x.get(e, 0)  # 0: no link off the grid

    on = {}
    for r in range(n):
        for c in range(m):
            b = model.NewBoolVar("")
            model.Add(sum(lit(e) for e in dirs(r, c)) == 2 * b)
            on[(r, c)] = b
    for (r, c), kind in circles.items():
        model.Add(on[(r, c)] == 1)
        R, L, D, U = (lit(e) for e in dirs(r, c))
        if kind == "W":
            # Straight: left = right (and so up = down).
            model.Add(L == R)
            # Across: turn left or right of it; up and down: turn above or below.
            h = model.NewBoolVar("")
            model.Add(L == h)
            # The cell before or after turns: its link further on is missing.
            for cond, pair in ((h, (("h", r, c - 2), ("h", r, c + 1))),
                               (h.Not(), (("v", r - 2, c), ("v", r + 1, c)))):
                far = [x[e] for e in pair if e in x]
                if len(far) == 2:
                    model.AddBoolOr([v.Not() for v in far]).OnlyEnforceIf(cond)
        else:
            model.Add(L + R == 1)
            for d, nxt in ((R, ("h", r, c + 1)), (L, ("h", r, c - 2)),
                           (D, ("v", r + 1, c)), (U, ("v", r - 2, c))):
                if isinstance(d, int):
                    continue
                model.Add(d <= lit(nxt))
    model.AddBoolOr(list(x.values()))

    def reject(sol):
        E = {e for e in x if sol[x[e]]}
        comps, _ = components(E)
        if len(comps) == 1:
            return False
        # A closed cycle must be the whole loop: when all of it is drawn, nothing else is.
        for comp in comps:
            model.Add(sum(x[e] for e in x if e not in comp) == 0).OnlyEnforceIf(
                [x[e] for e in comp])
        return True

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{e for e in x if s[x[e]]} for s in sols]


def make(n, m, difficulty, rng):
    while True:
        E = random_loop(n, m, rng)
        circles = circles_of(n, m, E)
        if len(solutions(n, m, circles)) == 1:
            break
    full = dict(circles)
    order = sorted(circles)
    rng.shuffle(order)
    for k in order:
        trial = dict(circles)
        del trial[k]
        if len(solutions(n, m, trial)) == 1:
            circles = trial
    # Easier puzzles get some of the removed circles back.
    extra = round({"easy": 0.6, "normal": 0.25, "hard": 0.0}[difficulty] * len(circles))
    back = [k for k in order if k not in circles][:extra]
    circles.update((k, full[k]) for k in back)
    sols = solutions(n, m, circles)
    assert len(sols) == 1 and sols[0] == E
    return E, circles


CH = {"W": "o", "B": "*"}


def spec_lines(n, m, circles):
    return [" ".join(CH.get(circles.get((r, c)), ".") for c in range(m)) for r in range(n)]


def answer_lines(n, m, E, circles):
    out = []
    for i in range(2 * n - 1):
        row = []
        for j in range(2 * m - 1):
            a, b = i // 2, j // 2
            if i % 2 == 0 and j % 2 == 0:
                row.append(CH.get(circles.get((a, b)), "."))
            elif i % 2 == 0:
                row.append("-" if ("h", a, b) in E else " ")
            elif j % 2 == 0:
                row.append("|" if ("v", a, b) in E else " ")
            else:
                row.append(" ")
        out.append("".join(row))
    return out


PLAN = [(6, 6, "easy"), (6, 6, "normal"), (6, 6, "hard"), (8, 8, "easy"), (8, 8, "normal"),
        (8, 8, "hard"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "normal"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        E, circles = make(n, m, d, rng)
        w = sum(v == "W" for v in circles.values())
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, circles), answer_lines(n, m, E, circles),
                              note=f"{len(circles)} circles ({w} white, "
                                   f"{len(circles) - w} black)."))
        print(n, m, d, len(circles), flush=True)
    write_game(Game("Masyu", "Masyu", "MA", "tools/gen/masyu.py", "Masyu.loop"), puzzles)


if __name__ == "__main__":
    main()
