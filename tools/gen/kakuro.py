"""Kakuro challenges: `python3 tools/gen/kakuro.py`.

The layout: the first row and the first column are black; black cells are added in pairs
(symmetric under a half turn) in random order, each pair kept when every white cell is still
in runs of at least 2 cells across and down and the white cells stay connected, until a share
of the cells is black and no run is longer than 9. A first fill of the white cells (runs all
different) is found by the solver, pushing the sums of a random share of the runs to an
extreme. The clues are the sums of the fill. While the clues have another solution (the solver
looks for one differing in as few cells as it can), a random cell where the two differ gets a
third digit, changing as few other cells as possible, and the clues are taken again; after 80
such changes another layout is tried. Every solver call uses one thread and a deterministic
time limit, so that the puzzles do not depend on timing (`count_solutions` only confirms the
final count).
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def runs_of(R, C, white):
    """The runs: (clue cell, 'a' or 'd', list of cells)."""
    out = []
    for r in range(R):
        for c in range(C):
            if white[r][c]:
                continue
            for d, (dr, dc) in (("a", (0, 1)), ("d", (1, 0))):
                cells = []
                i, j = r + dr, c + dc
                while i < R and j < C and white[i][j]:
                    cells.append((i, j))
                    i, j = i + dr, j + dc
                if cells:
                    out.append(((r, c), d, cells))
    return out


def run_len(R, C, white, r, c, dr, dc):
    n = 1
    for s in (1, -1):
        i, j = r + s * dr, c + s * dc
        while 0 <= i < R and 0 <= j < C and white[i][j]:
            n += 1
            i, j = i + s * dr, j + s * dc
    return n


def connected(R, C, white):
    cells = [(r, c) for r in range(R) for c in range(C) if white[r][c]]
    if not cells:
        return False
    seen = {cells[0]}
    todo = [cells[0]]
    while todo:
        r, c = todo.pop()
        for i, j in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)):
            if 0 <= i < R and 0 <= j < C and white[i][j] and (i, j) not in seen:
                seen.add((i, j))
                todo.append((i, j))
    return len(seen) == len(cells)


def layout_ok(R, C, white):
    """Every white cell in runs of 2 to 9 cells across and down."""
    return all(2 <= run_len(R, C, white, r, c, dr, dc) <= 9
               for r in range(R) for c in range(C) if white[r][c]
               for dr, dc in ((0, 1), (1, 0)))


def random_layout(R, C, density, rng):
    """Black cells added in pairs (a cell and its image under a half turn) in random order,
    each pair kept when no white cell is left in a run of one cell and the white cells stay
    connected; until the share `density` of the cells inside is black and no run is longer
    than 9."""
    inner = [(r, c) for r in range(1, R) for c in range(1, C)]
    target = int(density * len(inner))
    white = [[r > 0 and c > 0 for c in range(C)] for r in range(R)]

    def long_runs():
        return any(run_len(R, C, white, r, c, dr, dc) > 9
                   for r, c in inner if white[r][c] for dr, dc in ((0, 1), (1, 0)))

    while True:
        order = list(inner)
        rng.shuffle(order)
        changed = False
        for r, c in order:
            nblack = sum(not white[i][j] for i, j in inner)
            if nblack >= target and not long_runs():
                return white
            if not white[r][c]:
                continue
            pair = {(r, c), (R - r, C - c)}
            for i, j in pair:
                white[i][j] = False
            ok = connected(R, C, white) and all(
                run_len(R, C, white, i, j, dr, dc) >= 2
                for i, j in inner if white[i][j] for dr, dc in ((0, 1), (1, 0)))
            if ok:
                changed = True
            else:
                for i, j in pair:
                    white[i][j] = True
        if not changed:
            # Stuck: start again.
            white = [[r > 0 and c > 0 for c in range(C)] for r in range(R)]


def model_of(R, C, white, runs):
    model = cp_model.CpModel()
    x = {(r, c): model.NewIntVar(1, 9, f"x{r}_{c}")
         for r in range(R) for c in range(C) if white[r][c]}
    for _, _, cells in runs:
        model.AddAllDifferent([x[k] for k in cells])
    return model, x


def solve(model, x, det_time):
    """Solve with one thread and a deterministic time limit, so that the answer (and so the
    generated puzzles) do not depend on timing; the values of `x`, or None."""
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 0
    solver.parameters.max_deterministic_time = det_time
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return {k: solver.Value(v) for k, v in x.items()}


def first_fill(R, C, white, runs, weights):
    """A fill of the white cells (runs all different) maximizing `weights`."""
    model, x = model_of(R, C, white, runs)
    model.Maximize(sum(w * x[k] for k, w in weights.items()))
    return solve(model, x, 1.0)


def change_fill(R, C, white, runs, g, k, forbid, rng):
    """A fill with cell `k` not in `forbid`, changing as few cells of `g` as possible (ties
    broken at random)."""
    model, x = model_of(R, C, white, runs)
    model.AddLinearExpressionInDomain(
        x[k], cp_model.Domain.FromValues([v for v in range(1, 10) if v not in forbid]))
    cost = []
    for c in sorted(g):
        b = model.NewBoolVar("")
        model.Add(x[c] == g[c]).OnlyEnforceIf(b.Not())
        cost.append((10 + rng.randrange(3)) * b)
    model.Minimize(sum(cost))
    return solve(model, x, 0.5)


def other_solution(R, C, white, runs, sums, g):
    """A solution other than `g` with the same clues, differing from it in as few cells as the
    solver finds; None if there is none, {} if the solver did not decide. One solver thread
    with a deterministic time limit, so that the answer (and so the generated puzzles) do not
    depend on timing."""
    model, x = model_of(R, C, white, runs)
    for (k, d, cells) in runs:
        model.Add(sum(x[c] for c in cells) == sums[(k, d)])
    diff = []
    for k, v in x.items():
        b = model.NewBoolVar("")
        model.Add(v != g[k]).OnlyEnforceIf(b)
        model.Add(v == g[k]).OnlyEnforceIf(b.Not())
        diff.append(b)
    model.AddBoolOr(diff)
    model.Minimize(sum(diff))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 0
    solver.parameters.max_deterministic_time = 5.0
    st = solver.Solve(model)
    if st == cp_model.INFEASIBLE:
        return None
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return {}  # Not decided in time.
    return {k: solver.Value(v) for k, v in x.items()}


def solutions(R, C, white, runs, sums, limit=2):
    model, x = model_of(R, C, white, runs)
    for (k, d, cells) in runs:
        model.Add(sum(x[c] for c in cells) == sums[(k, d)])
    sols = count_solutions(model, list(x.values()), limit)
    return [{k: s[v] for k, v in x.items()} for s in sols]


def make(R, C, density, extreme, rng, steps=80):
    """A layout and a fill whose clues have only this solution. While the clues have another
    solution, a cell where the two differ gets a third digit (changing as few other cells as
    possible); after `steps` changes, another layout is tried."""
    tries = 0
    while True:
        tries += 1
        white = random_layout(R, C, density, rng)
        runs = runs_of(R, C, white)
        # Push the sums of a share of the runs to an extreme, and the digits a little at random.
        weights = {(r, c): rng.randrange(-3, 4)
                   for r in range(R) for c in range(C) if white[r][c]}
        for _, _, cells in runs:
            if rng.random() < extreme:
                s = rng.choice((10, -10))
                for k in cells:
                    weights[k] += s
        g = first_fill(R, C, white, runs, weights)
        for _ in range(steps):
            if g is None:
                break
            sums = {(k, d): sum(g[c] for c in cells) for k, d, cells in runs}
            other = other_solution(R, C, white, runs, sums, g)
            if other is None:
                sols = solutions(R, C, white, runs, sums)
                assert len(sols) == 1 and sols[0] == g
                return white, runs, g, sums, tries
            if not other:
                break
            k = rng.choice(sorted(c for c in g if other[c] != g[c]))
            g = change_fill(R, C, white, runs, g, k, {g[k], other[k]}, rng)


def spec_lines(R, C, white, sums):
    out = []
    for r in range(R):
        fields = []
        for c in range(C):
            if white[r][c]:
                fields.append("  .  ")
            else:
                d = sums.get(((r, c), "d"))
                a = sums.get(((r, c), "a"))
                fields.append(("" if d is None else str(d)).rjust(2) + "#"
                              + ("" if a is None else str(a)).ljust(2))
        out.append(" ".join(fields).rstrip())
    return out


def answer_lines(R, C, white, g):
    return [" ".join(str(g[(r, c)]) if white[r][c] else "#" for c in range(C)) for r in range(R)]


# (size, difficulty, share of black cells inside, share of runs with an extreme first sum)
PLAN = [(6, "easy", 0.15, 0.9), (7, "easy", 0.2, 0.9), (8, "easy", 0.25, 0.8),
        (8, "normal", 0.25, 0.5), (9, "normal", 0.25, 0.5), (10, "normal", 0.25, 0.5),
        (10, "hard", 0.25, 0.3), (11, "hard", 0.25, 0.3), (12, "normal", 0.25, 0.5),
        (12, "hard", 0.25, 0.3)]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, d, density, extreme in PLAN:
        white, runs, g, sums, tries = make(n, n, density, extreme, rng)
        nw = sum(map(sum, white))
        puzzles.append(Puzzle(n, n, d, spec_lines(n, n, white, sums), answer_lines(n, n, white, g),
                              note=f"{nw} white cells and {len(runs)} runs (so {len(runs)} clues)."))
        print(n, d, nw, len(runs), tries, flush=True)
    write_game(Game("Kakuro", "Kakuro", "KK", "tools/gen/kakuro.py", "Kakuro.grid"), puzzles)


if __name__ == "__main__":
    main()
