# Plan: puzzle proofs as data, a point-and-click web app, and a Lean checker

## Principles

* **A proof is data:** one JSON document, the same shape for every game. The web app produces it, and Lean checks it.
* **No typing.** Proofs are built only by clicking. The Lean tactics remain for VS Code users.
* **Explicit and verbose.** Every split and every leaf is written out. Lean checks; it never searches.
* **All three claims are supported:** Empty, Unique and Multiple.
* **Puzzles can be designed and shared** through the URL fragment. The site is fully static.

## 1. The data

### Proof tree, the same for every game

Splits are binary only: on an item, with one child for each value.

| Node | Meaning |
|---|---|
| `split item on off` | case on one item; each child gets the marks from `Rules.set` (including the game's forced masks) |
| `contra rule` | a trivial rule is broken here: the generic `overlap`, or one of the game's rules (Sudoku `rowMissing`/`colMissing`/`boxMissing`/`noDigit`/`peersClash`, Binairo `right`/`down`/`threeRow`/`threeCol`/`rowExcess`/`colExcess`) |
| `solved grid` | an explicit grid, valid, and every item at this leaf is marked and agrees with it |
| `open` | unexplored; allowed only in a Multiple proof and in drafts |

The claim follows from the leaves:

| Claim | The tree must have |
|---|---|
| Empty | only `contra` leaves |
| Unique | exactly one `solved` leaf, every other leaf `contra`, no `open` |
| Multiple | at least two `solved` leaves with different grids; `open` leaves allowed |

### JSON (`version: 1`)

```json
{
  "version": 1,
  "puzzle": {
    "game": "binairo", "rows": 6, "cols": 6,
    "spec": "|0 . 1 1 .x.\n|        x\n…",
    "meta": { "name": "…", "author": "…", "source": "…" }
  },
  "claim": "unique",
  "tree": {
    "split": [2, 3], "by": "user",
    "on":  { "contra": { "rule": "threeRow", "args": [2, 1, 1] }, "by": "auto-close" },
    "off": { "split": [0, 4], "by": "forced-moves", "on": …, "off": … }
  }
}
```

* Items are game coordinates: `[r, c, d]` for Sudoku, `[r, c]` for Binairo.
* The spec uses each game's existing text format.
* `by` records who made the node (`user` or a strategy's name). Lean ignores it.
* The puzzle is **embedded**, so the file is self-contained. There is no catalog lookup.
* `claim` is written only on final exports, and Lean checks that it matches the leaves.
* Drafts (any tree, with `open` leaves) use the same format without `claim`, for saving and sharing.

## 2. Lean

* **`Puzzles/Proof/Tree.lean` (generic).**
  * The tree type, with items stored as bits after parsing.
  * Structural checkers `checkEmpty`, `checkUnique f` and `checkMultiple f g`.
  * One soundness proof each, built from `Lookahead.Solving/Contra.lookahead`, `Contra.overlap`, `Solving.finish` and `Contra.none`.
  * Kernel rules: structural recursion only, `Nat` bit operations only, specs packed as numbers.
* **Per game, a `Proof.Game` instance:**
  * coordinates ↔ bit;
  * a `Rule` type with `check` and `check_sound`, as thin wrappers over the existing `Contra.*` lemmas;
  * a fast validity check for grids (reusing `Sudoku.finish_fast` and `Binairo.finish`).
* **`#check_proof "file.json"`:**
  1. Parse the JSON and the game's spec.
  2. **Print the puzzle and the claim**, so you can see what was proved.
  3. Build the `Answer` term as an `Expr` directly (no pretty-printing round trip, since trees are large): `{ claim := .unique (Sudoku.grid "…"), holds := Proof.unique_sound … (by decide +kernel) }`.
  4. Run the existing `#check_answer` checks (type, axioms, literal claim).

  Bugs in this command can't lead to a false acceptance: the kernel checks the term against the statement built from the embedded puzzle.
* **`lake exe puzzles verify file.json`:** a CLI wrapper around the same code.
* **`lake exe puzzles export`:** writes the catalog (the repo's `Challenges/`) and per-game tables as JSON for the site.
* **`lake exe puzzles check`:** prints the verdict only, for differential tests.

## 3. Web app (`web/`: Vite + TypeScript + Svelte 5, hand-made CSS, no component library)

### Two modes

* **Design.** A per-game editor, all point and click:
  * Sudoku: click a cell, then pick a digit from the palette.
  * Binairo: click a cell to cycle empty/black/white; click between two cells to cycle none/`=`/`x`; pick the board size.
  * Metadata fields.
  * A solver in a Web Worker reports "no solution / unique / multiple". It is a hint only and never writes proof data.
  * "Start solving" locks the puzzle. To change it afterwards, **fork it as a new puzzle**, which drops the tree.
* **Solve.**
  * The board shows the marks at the current leaf: Sudoku candidates as pencil marks, Binairo cells as black, white or unknown.
  * Clicking a candidate or an unknown cell splits on that item.
  * Strategies then run. The focus moves to the first open branch, or to the "on" branch if both are open.
  * When a branch closes, the cells of the broken rule light up briefly, and the focus jumps to the next open leaf.

### The tree is hidden

It shows only implicitly:
* a strip of the current assumptions above the board;
* the colour coding in the log;
* an "open leaves: N / next" indicator;
* the proof status (in progress, Empty, Unique or Multiple).

### Strategies (frontend only)

* Each strategy is set to **auto**, **button** or **hidden** from a collapsible dashboard, with settings saved per game.
* v1 has three:
  * auto-close (default: auto);
  * auto-finish (default: auto);
  * forced moves, i.e. depth-1 lookahead repeated until nothing changes (default: button).
* Strategies run in a **Web Worker** with cancellation, and return batches of operations.

### Log (UI only)

* An append-only list of atomic operations (`split`, `close`, `solve`, `prune`), coloured by author. It drives undo/redo.
* A back/forward stepper replays a strategy's batch one operation at a time, to understand big automatic steps.
* "Prune from here" turns a subtree back into an `open` leaf. Prune is the only destructive operation: nodes are never moved or reordered.

### Layout

* Dense and terminal-like: a top status bar (game, puzzle, mode, proof status, share, export).
* The **board is the large main panel**.
* Collapsible side and bottom panels: log, strategies, rule reference.

### Export, share and storage

* **Export to Lean** (`claim` filled in) is enabled only when the tree is final.
* **Save/share drafts** at any time.
* Share links: JSON, compressed with deflate-raw (`CompressionStream`) and base64url-encoded in the `#` fragment. There are two kinds: puzzle only, and puzzle + proof. Above about 32 KB the app warns and suggests downloading the file instead.
* Workspace storage: puzzles, trees, logs and settings in IndexedDB or localStorage.

### Start page

The repo's challenges, local progress per challenge, "design a new puzzle", and "open a link or file".

### Speed budgets

* Every interaction under 16 ms. The checker and rendering run on the main thread, with marks memoized per node.
* Under 100 KB gzipped for the first load, with one chunk per game.
* No Lean or WASM in the browser.

## 4. Keeping TS and Lean in sync (CI)

1. `lake build`, then `export`, then fail if the committed generated JSON differs.
2. Differential tests through `lake exe puzzles check` and TS on the corpus, mutated trees (wrong rule, wrong item, a dropped branch, a wrong grid) and random trees. Verdicts must match.
3. Run `#check_proof` on every corpus file.
4. Build the site and deploy to GitHub Pages.

## 5. Phases

0. **Lean spike.** Write the tree type, checkers and soundness proofs, and the Binairo and Sudoku instances. Hand-write the JSON for B001 and run `#check_proof` on it. **Time `decide +kernel` on a long Sudoku tree**: this is the go/no-go point.
1. Build the `#check_proof` command, `verify`, `export` and `check`. Build the corpus by converting the existing `Tests/*` tactic solutions; each lookahead is a split with one `contra` side.
2. Write the TS core (types, bitsets, checker, codec) and the two game modules, and add the differential tests to CI.
3. Build Solve mode: board, strategies in the worker, the log, status and export.
4. Build Design mode, sharing and the start page.
5. Polish against the speed budgets, then deploy.

**Future work:** a catalog backend serving more puzzles, more games, more strategies, Sudoku in other sizes, and a generic cardinality rule to make new games cheaper.

## 6. Risks to watch

* Kernel time on large trees. If it's too slow, split the check into per-subtree lemmas generated by `#check_proof`.
* URL size for long Sudoku proofs. There is the 32 KB warning, plus a fallback to downloading the file.
* TS and Lean rules drifting apart. The differential tests and the generated tables guard against this.

## 7. Status (2026-12-11)

**Built: the web app** in `web/` (see `web/README.md`).

* Home page with the repo's challenges, local progress, new puzzle, and opening files or share links.
* **Design** mode for both games: Sudoku clue editor, and Binairo cells, signs and size. Clashing clues are flagged and a solver in a Web Worker gives the hint. Starting a proof locks the puzzle, and fork makes an editable copy.
* **Solve** mode: click to split (right-click, or the "click assumes" toggle, for the other branch). There is an assumption strip with prune, open/solved leaf navigation, undo/redo, and the claim derived live (empty / unique / multiple).
* Strategies auto-close, auto-finish and forced moves, each set to auto / button / hidden per game. The log is colour-coded by author, with a step viewer.
* Export (final trees only), draft save, and share links (deflate-raw + base64url in `#s=`). The JSON is checked on import and when a link is opened.
* Tested with `npm test`. All 12 challenges are proved by the TS checker; S002 is empty, S003 multiple, the rest unique.

**Changes from the plan above**

* The claim in the JSON is an object with explicit grids: `"claim": {"kind": "unique", "grids": ["…"]}`.
* The challenge catalog is exported by `web/scripts/export-challenges.mjs`, which reads the Lean files, rather than by `lake exe puzzles export`.

**Built: the Lean side** (section 2).

* `Puzzles/Proof/Tree.lean` holds the tree (`split`, `overlap`, `contra`, `solved`, `todo`) and `Tree.check`, which walks it from the givens' marks with `Rules.set`. `Tree.check_sound` proves it once for all games, and `empty_sound`, `unique_sound` and `multiple_sound` turn it into the claims.
* `Puzzles/Sudoku/Proof.lean` and `Puzzles/Binairo/Proof.lean` each define a `Rule` type with `check`, and `check_sound` built on the existing `Contra.*` lemmas. They also prove the claims `none`, `unique` and `multiple`, where every hypothesis is an equation the kernel evaluates.
* `Puzzles/Proof/Check.lean` adds `#check_proof "file.json" [: Challenge] [as name]`. It parses the JSON and runs every check as compiled code first, so a bad node is reported by its path (`tree.on×52.off: …`). It then builds the `Answer` term as an `Expr`, with hypotheses proved by `Eq.refl`, and adds it as a definition that the kernel checks. Last, it runs the axiom and literal-claim checks of `#check_answer`. With `: Challenge`, the answer also gets the challenge's type, so `#check_answer` accepts it.
* `lake exe puzzles verify FILE` (kernel) and `lake exe puzzles check FILE` (compiled checks only) run the same code from the command line.
* `Tests/Proofs.lean` checks the 12 challenge proofs in `Tests/Proofs/`, which `WRITE_PROOFS=1 npm test` exports from the web app's code. S006 has 1,203 splits and checks in about 1 s; the whole file takes about 6 s.

**Changes from the plan above**

* A `multiple` claim is proved from its two grids alone (both valid, and different). The tree is not needed, and Lean does not check it.
* A `unique` proof may have several `solved` leaves, as long as they all hold the claimed grid.

**Not built:** the CI differential tests (section 4), and `lake exe puzzles export`.
