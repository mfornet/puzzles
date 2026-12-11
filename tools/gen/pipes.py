"""Pipes challenges: `python3 tools/gen/pipes.py`.

A network is a random spanning tree of the grid's cells with at most three links at a cell
(grown like Prim's algorithm, from random links leaving the tree). Its tiles are turned at
random. While the tiles allow another network, the tree is changed where the two differ: a link
of the other network is added and another link of the cycle it closes is removed (keeping at
most three links at a cell). A network is kept when it fits its difficulty: an easy puzzle is
solved by looking at neighbours alone (dropping a turn of a tile when no turn of a neighbour
agrees with it on the side they share, until nothing changes), a hard one is not, and a normal
one may be either.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

# A link ('h', r, c) joins cell (r, c) to (r, c + 1); ('v', r, c) joins (r, c) to (r + 1, c).
# Openings are tuples (up, right, down, left).


def ends(e):
    k, i, j = e
    return ((i, j), (i, j + 1)) if k == "h" else ((i, j), (i + 1, j))


def all_links(n, m):
    return [("h", i, j) for i in range(n) for j in range(m - 1)] + \
           [("v", i, j) for i in range(n - 1) for j in range(m)]


def dirs(r, c):
    """The links up, right, down, left of cell (r, c) (some may be off the grid)."""
    return ("v", r - 1, c), ("h", r, c), ("v", r, c), ("h", r, c - 1)


def openings(E, r, c):
    return tuple(int(e in E) for e in dirs(r, c))


def turn(o):
    u, r, d, l = o
    return (l, u, r, d)


def turns(o):
    out = []
    for _ in range(4):
        if o not in out:
            out.append(o)
        o = turn(o)
    return out


def random_tree(n, m, rng):
    links = set(all_links(n, m))
    while True:
        start = (rng.randrange(n), rng.randrange(m))
        tree, E, deg = {start}, set(), {}
        while len(tree) < n * m:
            front = [e for e in links if (ends(e)[0] in tree) != (ends(e)[1] in tree)
                     and deg.get(ends(e)[0], 0) < 3 and deg.get(ends(e)[1], 0) < 3]
            if not front:
                break
            e = rng.choice(sorted(front))
            E.add(e)
            for k in ends(e):
                tree.add(k)
                deg[k] = deg.get(k, 0) + 1
        if len(tree) == n * m:
            return E


def base_model(n, m, tiles):
    """The rules, with connectivity left to `cut`."""
    model = cp_model.CpModel()
    x = {e: model.NewBoolVar(str(e)) for e in all_links(n, m)}
    zero = model.NewConstant(0)
    for r in range(n):
        for c in range(m):
            vs = [x.get(e, zero) for e in dirs(r, c)]
            allowed = [o for o in turns(tiles[(r, c)])
                       if all(e in x or not b for e, b in zip(dirs(r, c), o))]
            model.AddAllowedAssignments(vs, allowed)
    model.Add(sum(x.values()) == n * m - 1)

    def cut(sol):
        """Refuse a network that is not connected, cutting it off."""
        E = {e for e in x if sol[x[e]]}
        comps = components(n, m, E)
        if len(comps) == 1:
            return False
        for comp in comps:
            model.AddBoolOr([x[e] for e in x if (ends(e)[0] in comp) != (ends(e)[1] in comp)])
        return True

    return model, x, cut


def solutions(n, m, tiles, limit=2):
    model, x, cut = base_model(n, m, tiles)
    sols = count_solutions(model, list(x.values()), limit, cut)
    return [{e for e in x if s[x[e]]} for s in sols]


def other_solution(n, m, tiles, E):
    """A network other than E that the tiles allow, or None. Found by one solver thread, so
    that the same network comes back every run."""
    model, x, cut = base_model(n, m, tiles)
    model.AddBoolOr([x[e].Not() if e in E else x[e] for e in x])
    while True:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.random_seed = 1
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            return None
        assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        sol = {v: solver.Value(v) for v in x.values()}
        if not cut(sol):
            return {e for e in x if sol[x[e]]}


def components(n, m, E):
    adj = {(r, c): [] for r in range(n) for c in range(m)}
    for e in E:
        a, b = ends(e)
        adj[a].append(b)
        adj[b].append(a)
    seen, comps = set(), []
    for s in adj:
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
    return comps


def tree_path(E, a, b):
    """The links of the path from a to b in the tree E."""
    adj = {}
    for e in E:
        p, q = ends(e)
        adj.setdefault(p, []).append((q, e))
        adj.setdefault(q, []).append((p, e))
    prev = {a: None}
    stack = [a]
    while stack:
        y = stack.pop()
        for z, e in adj.get(y, []):
            if z not in prev:
                prev[z] = (y, e)
                stack.append(z)
    path = []
    while b != a:
        y, e = prev[b]
        path.append(e)
        b = y
    return path


def degree(E, k):
    return sum(e in E for e in dirs(*k))


def perturb(E, other, rng):
    """Add a link of `other` not in E, and remove another link of the cycle it closes."""
    new = sorted(other - E)
    rng.shuffle(new)
    for f in new:
        a, b = ends(f)
        cycle = tree_path(E, a, b)
        ok = []
        for e in cycle:
            E2 = (E - {e}) | {f}
            if degree(E2, a) <= 3 and degree(E2, b) <= 3:
                ok.append(e)
        if ok:
            e = rng.choice(sorted(ok))
            return (E - {e}) | {f}
    return None


def solved_by_neighbours(n, m, tiles):
    """Whether dropping the turns that no neighbour's turn agrees with fixes every tile."""
    dom = {}
    for (r, c), t in tiles.items():
        dom[(r, c)] = [o for o in turns(t)
                       if not ((r == 0 and o[0]) or (c == m - 1 and o[1]) or
                               (r == n - 1 and o[2]) or (c == 0 and o[3]))]
    nb = [(-1, 0, 0, 2), (0, 1, 1, 3), (1, 0, 2, 0), (0, -1, 3, 1)]
    changed = True
    while changed:
        changed = False
        for (r, c) in dom:
            for dr, dc, mine, theirs in nb:
                k = (r + dr, c + dc)
                if k not in dom:
                    continue
                vals = {o[theirs] for o in dom[k]}
                keep = [o for o in dom[(r, c)] if o[mine] in vals]
                if len(keep) < len(dom[(r, c)]):
                    dom[(r, c)] = keep
                    changed = True
    return all(len(d) == 1 for d in dom.values())


def make(n, m, difficulty, rng):
    while True:
        E = random_tree(n, m, rng)
        for _ in range(60 * n):
            tiles = {(r, c): openings(E, r, c) for r in range(n) for c in range(m)}
            other = other_solution(n, m, tiles, E)
            if other is None:
                break
            E = perturb(E, other, rng)
            if E is None:
                break
        else:
            continue
        if E is None:
            continue
        easy = solved_by_neighbours(n, m, tiles)
        if difficulty != "normal" and easy != (difficulty == "easy"):
            continue
        given = {k: rng.choice(turns(t)) for k, t in tiles.items()}
        sols = solutions(n, m, given)
        assert len(sols) == 1 and sols[0] == E
        return E, given


GLYPH = {
    (1, 0, 0, 0): "╵", (0, 1, 0, 0): "╶", (0, 0, 1, 0): "╷", (0, 0, 0, 1): "╴",
    (1, 0, 1, 0): "│", (0, 1, 0, 1): "─",
    (1, 1, 0, 0): "└", (0, 1, 1, 0): "┌", (0, 0, 1, 1): "┐", (1, 0, 0, 1): "┘",
    (1, 1, 1, 0): "├", (0, 1, 1, 1): "┬", (1, 0, 1, 1): "┤", (1, 1, 0, 1): "┴",
}


def spec_lines(n, m, given):
    return [" ".join(GLYPH[given[(r, c)]] for c in range(m)) for r in range(n)]


def answer_lines(n, m, E):
    out = []
    for i in range(2 * n - 1):
        row = []
        for j in range(2 * m - 1):
            a, b = i // 2, j // 2
            if i % 2 == 0 and j % 2 == 0:
                row.append(GLYPH[openings(E, a, b)])
            elif i % 2 == 0:
                row.append("─" if ("h", a, b) in E else " ")
            elif j % 2 == 0:
                row.append("│" if ("v", a, b) in E else " ")
            else:
                row.append(" ")
        out.append("".join(row))
    return out


PLAN = [(4, 4, "easy"), (4, 4, "normal"), (5, 5, "easy"), (5, 5, "normal"), (5, 5, "hard"),
        (7, 7, "normal"), (7, 7, "hard"), (10, 10, "normal"), (10, 10, "hard"),
        (10, 10, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        E, given = make(n, m, d, rng)
        kinds = [sum(t) for t in given.values()]
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, given), answer_lines(n, m, E),
                              note=f"{kinds.count(1)} ends, {kinds.count(2)} straights and "
                                   f"corners, {kinds.count(3)} T's."))
        print(n, m, d, kinds.count(1), kinds.count(2), kinds.count(3), flush=True)
    write_game(Game("Pipes", "Pipes", "PI", "tools/gen/pipes.py", "Pipes.links"), puzzles)


if __name__ == "__main__":
    main()
