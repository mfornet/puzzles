"""Slitherlink challenges: `python3 tools/gen/slitherlink.py`.

A loop is the boundary of a random region of cells grown one cell at a time (kept only while
its boundary is one loop). The numbers are then removed in random order while the solution
stays unique: all the way for hard puzzles, down to a share of the cells for easier ones.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def edges_of(R, n, m):
    """Boundary sides of region R: ('h', i, j) dot (i,j)-(i,j+1); ('v', i, j) dot (i,j)-(i+1,j)."""
    E = set()
    for (r, c) in R:
        for e, other in ((("h", r, c), (r - 1, c)), (("h", r + 1, c), (r + 1, c)),
                         (("v", r, c), (r, c - 1)), (("v", r, c + 1), (r, c + 1))):
            if other not in R:
                E.add(e)
    return E


def ends(e):
    k, i, j = e
    return ((i, j), (i, j + 1)) if k == "h" else ((i, j), (i + 1, j))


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


def random_loop(n, m, rng):
    while True:
        R = {(rng.randrange(n), rng.randrange(m))}
        target = int(n * m * rng.uniform(0.5, 0.65))
        tries = 0
        while len(R) < target and tries < 20 * n * m:
            tries += 1
            r, c = rng.choice(sorted(R))
            dr, dc = rng.choice([(0, 1), (1, 0), (0, -1), (-1, 0)])
            k = (r + dr, c + dc)
            if not (0 <= k[0] < n and 0 <= k[1] < m) or k in R:
                continue
            if is_loop(edges_of(R | {k}, n, m)):
                R.add(k)
        if len(R) >= target:
            return edges_of(R, n, m)


def all_edges(n, m):
    return [("h", i, j) for i in range(n + 1) for j in range(m)] + \
           [("v", i, j) for i in range(n) for j in range(m + 1)]


def cell_sides(r, c):
    return [("h", r, c), ("h", r + 1, c), ("v", r, c), ("v", r, c + 1)]


def solutions(n, m, clues, limit=2):
    model = cp_model.CpModel()
    x = {e: model.NewBoolVar(str(e)) for e in all_edges(n, m)}
    for i in range(n + 1):
        for j in range(m + 1):
            inc = [x[e] for e in (("h", i, j), ("h", i, j - 1), ("v", i, j), ("v", i - 1, j)) if e in x]
            b = model.NewBoolVar("")
            model.Add(sum(inc) == 2 * b)
    for (r, c), k in clues.items():
        model.Add(sum(x[e] for e in cell_sides(r, c)) == k)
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
    E = random_loop(n, m, rng)
    full = {(r, c): sum(e in E for e in cell_sides(r, c)) for r in range(n) for c in range(m)}
    clues = dict(full)
    keep = {"easy": 0.55, "normal": 0.42, "hard": 0.0}[difficulty]
    order = list(clues)
    rng.shuffle(order)
    for k in order:
        if len(clues) <= keep * n * m:
            break
        trial = dict(clues)
        del trial[k]
        if len(solutions(n, m, trial)) == 1:
            clues = trial
    sols = solutions(n, m, clues)
    assert len(sols) == 1 and sols[0] == E
    return E, clues


def spec_lines(n, m, clues):
    return [" ".join(str(clues[(r, c)]) if (r, c) in clues else "." for c in range(m))
            for r in range(n)]


def answer_lines(n, m, E, clues):
    out = []
    for i in range(2 * n + 1):
        row = []
        for j in range(2 * m + 1):
            a, b = i // 2, j // 2
            if i % 2 == 0 and j % 2 == 0:
                row.append("+")
            elif i % 2 == 0:
                row.append("-" if ("h", a, b) in E else " ")
            elif j % 2 == 0:
                row.append("|" if ("v", a, b) in E else " ")
            else:
                row.append(str(clues[(a, b)]) if (a, b) in clues else " ")
        out.append("".join(row))
    return out


PLAN = [(5, 5, "easy"), (5, 5, "normal"), (5, 5, "hard"), (7, 7, "easy"), (7, 7, "normal"),
        (7, 7, "hard"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "hard"), (15, 15, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        E, clues = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), answer_lines(n, m, E, clues),
                              note=f"{len(clues)} numbers."))
        print(n, m, d, len(clues), flush=True)
    write_game(Game("Slitherlink", "Slitherlink", "L", "tools/gen/slitherlink.py",
                    "Slitherlink.loop"), puzzles)


if __name__ == "__main__":
    main()
