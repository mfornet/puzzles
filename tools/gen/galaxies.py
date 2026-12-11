"""Galaxies challenges: `python3 tools/gen/galaxies.py`.

Points are in doubled coordinates: cell (r, c) is the point (2 r + 1, 2 c + 1), the side between
cells (r, c) and (r, c + 1) the point (2 r + 1, 2 c + 2), the corner where cells (r, c) to
(r + 1, c + 1) meet the point (2 r + 2, 2 c + 2). The half-turn about a centre (y, x) takes the
point (Y, X) to (2 y - Y, 2 x - X).

A random division into regions symmetric about their centres is grown one region at a time:
from a random free cell, a centre at the cell, at the middle of a side or at a corner (when the
cells around it are free), then pairs of free cells symmetric about the centre, one of them next
to the region, until the region reaches a random size (larger for harder puzzles) or cannot
grow. Then two regions side by side are merged, as long as some are, when together they are
symmetric about the centre of the rectangle around them and not too large. Every region's centre is given (Galaxies needs all of them), so a division is kept only
when the solver finds it is the only solution; otherwise another division is drawn.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def nbrs(n, m, k):
    r, c = k
    for dr, dc in DIRS:
        if 0 <= r + dr < n and 0 <= c + dc < m:
            yield (r + dr, c + dc)


def mirror(n, m, z, k):
    """The cell symmetric to cell k about the point z (doubled coordinates), or None."""
    y, x = z
    Y, X = 2 * y - (2 * k[0] + 1), 2 * x - (2 * k[1] + 1)
    if 0 < Y < 2 * n and 0 < X < 2 * m:
        return ((Y - 1) // 2, (X - 1) // 2)
    return None


def cells_at(z):
    """The cells of which the point z is the centre, a side's middle, or a corner."""
    y, x = z
    rs = [(y - 1) // 2] if y % 2 else [y // 2 - 1, y // 2]
    cs = [(x - 1) // 2] if x % 2 else [x // 2 - 1, x // 2]
    return [(r, c) for r in rs for c in cs]


def random_division(n, m, rng, max_size, p_seed):
    """Regions as {centre: set of cells}. A bigger centre (side or corner) is tried first with
    probability `p_seed`."""
    region_of = {}
    regions = {}
    while len(region_of) < n * m:
        free = [(r, c) for r in range(n) for c in range(m) if (r, c) not in region_of]
        r, c = rng.choice(free)
        options = [(2 * r + 1, 2 * c + 1)]
        if rng.random() < p_seed:
            big = [(2 * r + 1, 2 * c + 2), (2 * r + 2, 2 * c + 1), (2 * r + 2, 2 * c + 2),
                   (2 * r + 1, 2 * c), (2 * r, 2 * c + 1), (2 * r, 2 * c), (2 * r, 2 * c + 2),
                   (2 * r + 2, 2 * c)]
            rng.shuffle(big)
            options = big + options
        for z in options:
            if not (0 < z[0] < 2 * n and 0 < z[1] < 2 * m):
                continue
            seed = cells_at(z)
            if all(0 <= k[0] < n and 0 <= k[1] < m and k not in region_of for k in seed):
                break
        R = set(seed)
        target = rng.randint(max(len(R), max_size // 2), max_size)
        while len(R) < target:
            cand = sorted({k for q in R for k in nbrs(n, m, q)
                           if k not in R and k not in region_of})
            cand = [k for k in cand if (mk := mirror(n, m, z, k)) is not None
                    and mk not in region_of and mk not in R]
            if not cand:
                break
            k = rng.choice(cand)
            R |= {k, mirror(n, m, z, k)}
        regions[z] = R
        for k in R:
            region_of[k] = z
    return merge(n, m, regions, rng, max_size)


def merge(n, m, regions, rng, max_size):
    """Merge two regions side by side, as long as some do, when together they are symmetric
    about the centre of the rectangle around them and not larger than `max_size`."""
    regions = dict(regions)
    while True:
        region_of = {k: z for z, R in regions.items() for k in R}
        pairs = sorted({tuple(sorted((region_of[k], region_of[q])))
                        for k in region_of for q in nbrs(n, m, k)
                        if region_of[k] != region_of[q]})
        rng.shuffle(pairs)
        for a, b in pairs:
            U = regions[a] | regions[b]
            if len(U) > max_size:
                continue
            z = (min(r for r, _ in U) + max(r for r, _ in U) + 1,
                 min(c for _, c in U) + max(c for _, c in U) + 1)
            if all(mirror(n, m, z, k) in U for k in U) and all(k in U for k in cells_at(z)):
                del regions[a], regions[b]
                regions[z] = U
                break
        else:
            return regions


def components(cells, n, m):
    cells = set(cells)
    seen, comps = set(), []
    for s in sorted(cells):
        if s in seen:
            continue
        comp, stack = {s}, [s]
        seen.add(s)
        while stack:
            q = stack.pop()
            for y in nbrs(n, m, q):
                if y in cells and y not in seen:
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        comps.append(comp)
    return comps


def solutions(n, m, centres, limit=2):
    model = cp_model.CpModel()
    cells = [(r, c) for r in range(n) for c in range(m)]
    x = {}
    for z in centres:
        for k in cells:
            if mirror(n, m, z, k) is not None:
                x[(k, z)] = model.NewBoolVar("")
    for k in cells:
        model.AddExactlyOne([x[(k, z)] for z in centres if (k, z) in x])
    for z in centres:
        for k in cells_at(z):
            model.Add(x[(k, z)] == 1)
        for k in cells:
            if (k, z) in x:
                model.AddImplication(x[(k, z)], x[(mirror(n, m, z, k), z)])

    def reject(sol):
        bad = False
        for z in centres:
            R = {k for k in cells if (k, z) in x and sol[x[(k, z)]]}
            for comp in components(R, n, m):
                if cells_at(z)[0] in comp:
                    continue
                bad = True
                # A piece of the region away from its centre needs a neighbour in the region.
                border = {q for k in comp for q in nbrs(n, m, k)} - comp
                model.AddBoolOr([x[(k, z)].Not() for k in comp]
                                + [x[(q, z)] for q in border if (q, z) in x])
        return bad

    sols = count_solutions(model, list(x.values()), limit, reject)
    return [{z: {k for k in cells if (k, z) in x and s[x[(k, z)]]} for z in centres}
            for s in sols]


def make(n, m, difficulty, rng):
    max_size, p_seed = {"easy": (6, 0.3), "normal": (10, 0.5), "hard": (16, 0.6)}[difficulty]
    tries = 0
    while True:
        tries += 1
        regions = random_division(n, m, rng, max_size, p_seed)
        # Hard puzzles: few regions of one cell (they are given away by their centre).
        if difficulty == "hard" and sum(len(R) == 1 for R in regions.values()) > 2 \
                and tries < 200:
            continue
        sols = solutions(n, m, sorted(regions))
        if len(sols) == 1:
            assert sols[0] == regions
            return regions


def picture(n, m, regions, walls):
    """The doubled grid: `+` corners, `.` cells, `o` centres, and the walls if `walls`."""
    region_of = {k: z for z, R in regions.items() for k in R}

    def wall(a, b):
        return region_of.get(a) != region_of.get(b) or a not in region_of

    out = []
    for i in range(2 * n + 1):
        row = []
        for j in range(2 * m + 1):
            r, c = (i - 1) // 2, (j - 1) // 2
            if (i, j) in regions:
                row.append("o")
            elif i % 2 == 0 and j % 2 == 0:
                row.append("+")
            elif i % 2 == 0:
                border = i == 0 or i == 2 * n
                row.append("-" if border or (walls and wall((i // 2 - 1, c), (i // 2, c)))
                           else " ")
            elif j % 2 == 0:
                border = j == 0 or j == 2 * m
                row.append("|" if border or (walls and wall((r, j // 2 - 1), (r, j // 2)))
                           else " ")
            else:
                row.append(" " if walls else ".")
        out.append("".join(row))
    return out


PLAN = [(5, 5, "easy"), (5, 5, "normal"), (7, 7, "easy"), (7, 7, "normal"), (7, 7, "hard"),
        (10, 10, "easy"), (10, 10, "normal"), (10, 10, "normal"), (10, 10, "hard"),
        (10, 10, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, d in PLAN:
        regions = make(n, m, d, rng)
        puzzles.append(Puzzle(n, m, d, picture(n, m, regions, False),
                              picture(n, m, regions, True),
                              note=f"{len(regions)} centres."))
        print(n, m, d, len(regions), flush=True)
    write_game(Game("Galaxies", "Galaxies", "GA", "tools/gen/galaxies.py", "Galaxies.walls"),
               puzzles)


if __name__ == "__main__":
    main()
