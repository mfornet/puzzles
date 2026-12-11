"""Slant challenges: `python3 tools/gen/slant.py`.

A full grid of diagonals is drawn cell by cell in random order, each cell taking a random
diagonal that closes no loop (the other one if it does; the grid is started again in the rare
case that both would). The numbers of all the grid points are derived from it, then removed in
random order while the solution stays unique: all the way for hard puzzles, down to a share of
the points for easier ones. The solver forbids loops lazily: every loop it finds in a
solution is cut off (one of its diagonals must change), and the cuts are kept for the later
uniqueness checks of the same grid size (a loop is a loop whatever the numbers).
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

# A cell holds True for `\` (joining its top left and bottom right corners), False for `/`.


def ends(r, c, back):
    return ((r, c), (r + 1, c + 1)) if back else ((r, c + 1), (r + 1, c))


def find(par, x):
    while par.setdefault(x, x) != x:
        par[x] = par.setdefault(par[x], par[x])
        x = par[x]
    return x


def random_grid(n, m, rng):
    while True:
        par = {}
        d = {}
        cells = [(r, c) for r in range(n) for c in range(m)]
        rng.shuffle(cells)
        ok = True
        for (r, c) in cells:
            first = rng.random() < 0.5
            for back in (first, not first):
                a, b = ends(r, c, back)
                ra, rb = find(par, a), find(par, b)
                if ra != rb:
                    par[ra] = rb
                    d[(r, c)] = back
                    break
            else:
                ok = False
                break
        if ok:
            return d


def touches(d, n, m, i, j):
    """The number of diagonals touching grid point (i, j)."""
    t = 0
    for (r, c, back) in ((i - 1, j - 1, True), (i - 1, j, False), (i, j - 1, False), (i, j, True)):
        if 0 <= r < n and 0 <= c < m and d[(r, c)] == back:
            t += 1
    return t


def find_loop(d, n, m):
    """The cells of a loop of diagonals, if there is one (else None): the diagonals are added
    one by one to a forest; the first one joining two connected points closes a loop, made of
    it and of the path between its ends in the forest."""
    adj = {}
    for (r, c) in sorted(d):
        a, b = ends(r, c, d[(r, c)])
        # Path from a to b in the forest so far (breadth first search).
        prev = {a: None}
        queue = [a]
        while queue and b not in prev:
            p = queue.pop(0)
            for q, cell in adj.get(p, []):
                if q not in prev:
                    prev[q] = (p, cell)
                    queue.append(q)
        if b in prev:
            loop = [(r, c)]
            y = b
            while prev[y] is not None:
                y, cell = prev[y]
                loop.append(cell)
            return loop
        adj.setdefault(a, []).append((b, (r, c)))
        adj.setdefault(b, []).append((a, (r, c)))
    return None


class Solver:
    def __init__(self, n, m):
        self.n, self.m = n, m
        self.cuts = []  # loops found so far: lists of (cell, back)

    def solutions(self, clues, limit=2):
        n, m = self.n, self.m
        model = cp_model.CpModel()
        x = {(r, c): model.NewBoolVar(f"x{r}_{c}") for r in range(n) for c in range(m)}

        def lit(cell, back):
            return x[cell] if back else x[cell].Not()

        for (i, j), k in clues.items():
            terms = []
            for (r, c, back) in ((i - 1, j - 1, True), (i - 1, j, False), (i, j - 1, False),
                                 (i, j, True)):
                if 0 <= r < n and 0 <= c < m:
                    terms.append(x[(r, c)] if back else 1 - x[(r, c)])
            model.Add(sum(terms) == k)
        # The smallest loops: a diamond around a grid point.
        for r in range(n - 1):
            for c in range(m - 1):
                model.AddBoolOr([x[(r, c)], x[(r, c + 1)].Not(), x[(r + 1, c)].Not(),
                                 x[(r + 1, c + 1)]])
        for loop in self.cuts:
            model.AddBoolOr([lit(cell, back).Not() for cell, back in loop])

        def reject(sol):
            d = {k: bool(sol[v]) for k, v in x.items()}
            loop = find_loop(d, n, m)
            if loop is None:
                return False
            cut = [(cell, d[cell]) for cell in loop]
            self.cuts.append(cut)
            model.AddBoolOr([lit(cell, back).Not() for cell, back in cut])
            return True

        sols = count_solutions(model, list(x.values()), limit, reject)
        return [{k: bool(s[v]) for k, v in x.items()} for s in sols]


def make(n, m, difficulty, rng):
    solver = Solver(n, m)
    d = random_grid(n, m, rng)
    clues = {(i, j): touches(d, n, m, i, j) for i in range(n + 1) for j in range(m + 1)}
    keep = {"easy": 0.6, "normal": 0.5, "hard": 0.0}[difficulty]
    order = list(clues)
    rng.shuffle(order)
    total = len(clues)
    for k in order:
        if len(clues) <= keep * total:
            break
        trial = dict(clues)
        del trial[k]
        if len(solver.solutions(trial)) == 1:
            clues = trial
    sols = solver.solutions(clues)
    assert len(sols) == 1 and sols[0] == d
    return d, clues


def spec_lines(n, m, clues):
    return [" ".join(str(clues[(i, j)]) if (i, j) in clues else "." for j in range(m + 1))
            for i in range(n + 1)]


def answer_lines(n, m, d, clues):
    out = []
    for i in range(2 * n + 1):
        row = []
        for j in range(2 * m + 1):
            a, b = i // 2, j // 2
            if i % 2 == 0 and j % 2 == 0:
                row.append(str(clues[(a, b)]) if (a, b) in clues else "+")
            elif i % 2 == 1 and j % 2 == 1:
                row.append("╲" if d[(a, b)] else "╱")
            else:
                row.append(" ")
        out.append("".join(row))
    return out


PLAN = [(5, 5, "easy"), (5, 5, "normal"), (5, 5, "hard"), (7, 7, "easy"), (7, 7, "normal"),
        (7, 7, "hard"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "normal"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, diff in PLAN:
        d, clues = make(n, m, diff, rng)
        puzzles.append(Puzzle(n, m, diff, spec_lines(n, m, clues), answer_lines(n, m, d, clues),
                              note=f"{len(clues)} numbers (of {(n + 1) * (m + 1)} grid points)."))
        print(n, m, diff, len(clues), flush=True)
    write_game(Game("Slant", "Slant", "SL", "tools/gen/slant.py", "Slant.diagonals"), puzzles)


if __name__ == "__main__":
    main()
