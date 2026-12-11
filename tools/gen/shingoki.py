"""Shingoki challenges: `python3 tools/gen/shingoki.py`.

A random loop through the cell centres is built as for Masyu (`masyu.random_loop`). Every cell
of the loop starts with a circle, white where the loop goes straight, black where it turns,
with its number: the sum of the lengths of the two straight segments leaving it. (A loop that
these do not fix is dropped.) Then, cell by cell in random order, the circle is removed if the
solution stays unique, else only its number if it stays unique, down to a minimal set of
clues; easier puzzles get back some of the removed clues (60% more for easy, 25% more for
normal). Numbers above 9 are written with letters (`a` = 10, …).
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from masyu import all_links, components, dirs, random_loop, answer_lines  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

# A link ('h', r, c) joins cell (r, c) to (r, c + 1); ('v', r, c) joins (r, c) to (r + 1, c).
# Clues: {cell: (kind, number or None)}, kind 'W' (straight) or 'B' (turn).

STEP = {"R": (0, 1), "L": (0, -1), "D": (1, 0), "U": (-1, 0)}


def link(r, c, d):
    """The link leaving cell (r, c) in direction d."""
    return {"R": ("h", r, c), "L": ("h", r, c - 1), "D": ("v", r, c), "U": ("v", r - 1, c)}[d]


def full_clues(n, m, E):
    out = {}
    for r in range(n):
        for c in range(m):
            R, L, D, U = (e in E for e in dirs(r, c))
            if R + L + D + U == 0:
                continue
            total = 0
            for d, (dr, dc) in STEP.items():
                i, j = r, c
                while link(i, j, d) in E:
                    total += 1
                    i, j = i + dr, j + dc
            out[(r, c)] = ("W" if (L and R) or (U and D) else "B", total)
    return out


def solutions(n, m, clues, limit=2):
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
    run = {}
    if any(num is not None for _, num in clues.values()):
        # run[d][(r, c)]: the number of links in a row from (r, c) in direction d.
        for d, (dr, dc) in STEP.items():
            run[d] = {(r, c): model.NewIntVar(0, max(n, m), "") for r in range(n)
                      for c in range(m)}
        for d, (dr, dc) in STEP.items():
            for (r, c), v in run[d].items():
                e = lit(link(r, c, d))
                if isinstance(e, int):
                    model.Add(v == 0)
                    continue
                model.Add(v == run[d][(r + dr, c + dc)] + 1).OnlyEnforceIf(e)
                model.Add(v == 0).OnlyEnforceIf(e.Not())
    for (r, c), (kind, num) in clues.items():
        model.Add(on[(r, c)] == 1)
        R, L, D, U = (lit(e) for e in dirs(r, c))
        if kind == "W":
            model.Add(L == R)
        else:
            model.Add(L + R == 1)
        if num is not None:
            model.Add(sum(run[d][(r, c)] for d in STEP) == num)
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


def unique(n, m, clues):
    return len(solutions(n, m, clues)) == 1


def make(n, m, difficulty, rng):
    while True:
        E = random_loop(n, m, rng)
        full = full_clues(n, m, E)
        if unique(n, m, full):
            break
    clues = dict(full)
    order = sorted(clues)
    rng.shuffle(order)
    removed = []  # ('c', cell) circle (and number) removed, ('n', cell) only its number
    for k in order:
        trial = dict(clues)
        del trial[k]
        if unique(n, m, trial):
            clues = trial
            removed.append(("c", k))
            continue
        if clues[k][1] is not None:
            trial = dict(clues)
            trial[k] = (clues[k][0], None)
            if unique(n, m, trial):
                clues = trial
                removed.append(("n", k))
    # Easier puzzles get some of the removed clues back.
    size = len(clues) + sum(num is not None for _, num in clues.values())
    extra = round({"easy": 0.6, "normal": 0.25, "hard": 0.0}[difficulty] * size)
    for what, k in removed[:extra]:
        if what == "c":
            clues[k] = (full[k][0], None)
        else:
            clues[k] = full[k]
    sols = solutions(n, m, clues)
    assert len(sols) == 1 and sols[0] == E
    return E, clues


CH = {"W": "o", "B": "*"}
DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz"


def spec_lines(n, m, clues):
    out = []
    for r in range(n):
        cells = []
        for c in range(m):
            if (r, c) in clues:
                kind, num = clues[(r, c)]
                cells.append(CH[kind] + (DIGITS[num] if num is not None else " "))
            else:
                cells.append(". ")
        out.append(" ".join(cells))
    return out


PLAN = [(6, 6, "easy"), (6, 6, "normal"), (6, 6, "hard"), (8, 8, "easy"), (8, 8, "normal"),
        (8, 8, "hard"), (10, 10, "normal"), (10, 10, "hard"), (12, 12, "normal"),
        (12, 12, "hard")]


def main():
    rng = random.Random(2027)
    puzzles = []
    for n, m, d in PLAN:
        E, clues = make(n, m, d, rng)
        w = sum(k == "W" for k, _ in clues.values())
        nums = sum(num is not None for _, num in clues.values())
        circles = {k: v[0] for k, v in clues.items()}
        puzzles.append(Puzzle(n, m, d, spec_lines(n, m, clues), answer_lines(n, m, E, circles),
                              note=f"{len(clues)} circles ({w} white, {len(clues) - w} "
                                   f"black), {nums} of them with a number."))
        print(n, m, d, len(clues), nums, flush=True)
    write_game(Game("Shingoki", "Shingoki", "SG", "tools/gen/shingoki.py", "Shingoki.loop"),
               puzzles)


if __name__ == "__main__":
    main()
