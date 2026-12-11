# lean puzzles — web app

A static, point-and-click app for building **proofs as data** about logic puzzles
(Sudoku and Binairo+). See [`../docs/web-plan.md`](../docs/web-plan.md) for the design.

```bash
npm install
npm run dev        # http://localhost:5173
npm test           # core checker, games, solver, share codec (vitest)
npm run build      # static site in dist/ (relative paths: host it anywhere)
```

`npm run export-challenges` refreshes `src/generated/challenges.json` from `../Challenges/**`.
`WRITE_PROOFS=1 npm test` writes a full proof of every challenge to `../Tests/Proofs/`, which
`../Tests/Proofs.lean` checks in Lean.

## Checking an export in Lean

```lean
import Puzzles
#check_proof "my-puzzle.proof.json"
```

or `lake exe puzzles verify my-puzzle.proof.json` from the repository root. The kernel checks
the proof against the puzzle written in the file (see `Puzzles/Proof/Check.lean`).

## Layout

| Path | What |
| --- | --- |
| `src/core/` | Data types, marks (`Rules.set`), proof tree with undo, the checker (TS twin of the Lean one), JSON + share-link codec |
| `src/games/` | Sudoku and Binairo+: items, forced masks, contradiction rules, validity, spec formats — mirroring `Puzzles/Sudoku` and `Puzzles/Binairo` |
| `src/strategies/` | Forced moves and the design-mode solver, run in a Web Worker |
| `src/state/` | Workspace (localStorage), settings, the solve session (focus, log, undo/redo), routing |
| `src/ui/` | Home, Design and Solve views, boards and panels |

## Proof JSON (`version: 1`)

```json
{
  "version": 1,
  "puzzle": { "game": "sudoku", "rows": 9, "cols": 9, "spec": "..5.1.9..", "meta": { "name": "…" } },
  "claim": { "kind": "unique", "grids": ["345216978…"] },
  "tree": { "split": [0, 8, 8], "by": "user",
            "on":  { "contra": { "rule": "rowMissing", "args": [3, 7] }, "by": "auto-close" },
            "off": { "solved": "345216978…", "by": "auto-finish" } }
}
```

* Items: `[r, c, d]` for Sudoku (0-based row/column, digit 1–9), `[r, c]` for Binairo (on = black).
* Leaves: `contra` (a named rule, or `overlap` with an item), `solved` (an explicit grid), `open`.
* `claim` is present only in final exports: `empty` (no grids), `unique` (one), `multiple` (two).
* Rules and their arguments are documented at the top of `src/games/sudoku.ts` and `src/games/binairo.ts`.
