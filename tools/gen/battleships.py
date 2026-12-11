"""Battleships challenges: `python3 tools/gen/battleships.py`.

The fleet of each size is placed at random, longest ships first, each on random free cells
that touch no ship placed before (not even diagonally). Every row and column gets its number of
ship cells. Then, while the solver finds a second solution, a random cell where the two
solutions differ is revealed (as it is in the hidden fleet). Easy puzzles then get a few more
revealed cells; for hard ones the revealed cells are removed again in random order while the
solution stays unique. All row and column numbers are always given.

The solver places ships: one unknown for each possible ship (a length of the fleet, a first
cell and a direction), so the fleet is exact, and a ship forbids ship cells in the cells around
it.
"""

import random
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from common import Game, Puzzle, write_game, count_solutions  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402


def placements(n, m, L):
    out = []
    for r in range(n):
        for c in range(m):
            if c + L <= m:
                out.append([(r, c + i) for i in range(L)])
            if L > 1 and r + L <= n:
                out.append([(r + i, c) for i in range(L)])
    return out


def halo(n, m, cells):
    s = set(cells)
    return {(r + dr, c + dc) for (r, c) in cells for dr in (-1, 0, 1) for dc in (-1, 0, 1)
            if 0 <= r + dr < n and 0 <= c + dc < m and (r + dr, c + dc) not in s}


def build(n, m, fleet, rowc, colc, revealed):
    model = cp_model.CpModel()
    x = {(r, c): model.NewBoolVar(f"x{r},{c}") for r in range(n) for c in range(m)}
    cover = {k: [] for k in x}
    for L, cnt in fleet.items():
        ps = []
        for cells in placements(n, m, L):
            p = model.NewBoolVar("")
            ps.append(p)
            for k in cells:
                cover[k].append(p)
            for h in halo(n, m, cells):
                model.AddImplication(p, x[h].Not())
        model.Add(sum(ps) == cnt)
    for k in x:
        model.Add(sum(cover[k]) == x[k])
    for r, v in rowc.items():
        model.Add(sum(x[r, c] for c in range(m)) == v)
    for c, v in colc.items():
        model.Add(sum(x[r, c] for r in range(n)) == v)
    for k, b in revealed.items():
        model.Add(x[k] == int(b))
    return model, x


def other_solution(n, m, fleet, rowc, colc, revealed, S):
    """A solution other than the ship cells `S`, or None."""
    model, x = build(n, m, fleet, rowc, colc, revealed)
    model.AddBoolOr([x[k].Not() if k in S else x[k] for k in x])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 8
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    if st == cp_model.INFEASIBLE:
        return None
    return {k for k in x if solver.Value(x[k])}


def place(n, m, fleet, rng):
    while True:
        S, ok = set(), True
        for L in sorted(fleet, reverse=True):
            for _ in range(fleet[L]):
                cands = [cells for cells in placements(n, m, L)
                         if not any(k in S for k in cells)
                         and not any(h in S for h in halo(n, m, cells))]
                if not cands:
                    ok = False
                    break
                S.update(rng.choice(cands))
            if not ok:
                break
        if ok:
            return S


def make(n, m, fleet, difficulty, rng):
    S = place(n, m, fleet, rng)
    rowc = {r: sum((r, c) in S for c in range(m)) for r in range(n)}
    colc = {c: sum((r, c) in S for r in range(n)) for c in range(m)}
    revealed = {}
    while True:
        T = other_solution(n, m, fleet, rowc, colc, revealed, S)
        if T is None:
            break
        k = rng.choice(sorted(S ^ T))
        revealed[k] = k in S
    if difficulty == "easy":
        rest = sorted(k for k in ((r, c) for r in range(n) for c in range(m))
                      if k not in revealed)
        for k in rng.sample(rest, max(2, n * m // 18)):
            revealed[k] = k in S
    elif difficulty == "hard":
        order = sorted(revealed)
        rng.shuffle(order)
        for k in order:
            trial = dict(revealed)
            del trial[k]
            if other_solution(n, m, fleet, rowc, colc, trial, S) is None:
                revealed = trial
    model, x = build(n, m, fleet, rowc, colc, revealed)
    sols = count_solutions(model, list(x.values()), 2)
    assert len(sols) == 1 and {k for k in x if sols[0][x[k]]} == S
    return S, rowc, colc, revealed


def num(v):
    return "." if v is None else "0123456789abcdefghijklmnopqrstuvwxyz"[v]


def lines(n, m, rowc, colc, fleet, revealed, S=None):
    out = []
    for r in range(n):
        cells = []
        for c in range(m):
            if S is not None:
                cells.append("#" if (r, c) in S else ".")
            elif (r, c) in revealed:
                cells.append("#" if revealed[r, c] else "~")
            else:
                cells.append(".")
        out.append(" ".join(cells + [num(rowc.get(r))]))
    out.append(" ".join(num(colc.get(c)) for c in range(m)))
    if S is None:
        out.append(" ".join(num(fleet.get(L, 0)) for L in range(1, max(fleet) + 1)))
    return out


def fleet_text(fleet):
    return ", ".join(f"{fleet[L]}×{L}" for L in sorted(fleet, reverse=True))


F6 = {3: 1, 2: 2, 1: 3}
F8 = {4: 1, 3: 2, 2: 3, 1: 4}
F10 = {4: 1, 3: 2, 2: 3, 1: 4}
F12 = {5: 1, 4: 1, 3: 2, 2: 3, 1: 4}
PLAN = [(6, 6, F6, "easy"), (6, 6, F6, "normal"), (8, 8, F8, "easy"), (8, 8, F8, "normal"),
        (8, 8, F8, "hard"), (10, 10, F10, "normal"), (10, 10, F10, "hard"),
        (12, 12, F12, "normal"), (12, 12, F12, "hard"), (12, 12, F12, "hard")]


def main():
    rng = random.Random(2026)
    puzzles = []
    for n, m, fleet, d in PLAN:
        S, rowc, colc, revealed = make(n, m, fleet, d, rng)
        puzzles.append(Puzzle(n, m, d, lines(n, m, rowc, colc, fleet, revealed),
                              lines(n, m, rowc, colc, fleet, revealed, S),
                              note=f"Fleet {fleet_text(fleet)}; {len(revealed)} revealed "
                                   f"cells."))
        print(n, m, d, len(revealed), flush=True)
    write_game(Game("Battleships", "Battleships", "BS", "tools/gen/battleships.py",
                    "Battleships.ships"), puzzles)


if __name__ == "__main__":
    main()
