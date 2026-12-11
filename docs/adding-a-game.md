# Adding a puzzle game

How the games from puzzle-loop.com and its sister sites are added. Slitherlink is the
reference: read `Puzzles/Slitherlink/Basic.lean`, `tools/gen/slitherlink.py`,
`Challenges/Slitherlink/L001.lean` and `Tests/Slitherlink.lean` first.

A game `G` is these files, and nothing else (the shared files `Puzzles.lean`,
`Challenges.lean`, `Puzzles/Grid.lean`, `Puzzles/GridTactic.lean` and `tools/gen/common.py`
are wired up separately):

| File | What |
| --- | --- |
| `Puzzles/G/Basic.lean` | the rules |
| `Puzzles/G.lean` | `import Puzzles.G.Basic`, with a one-line comment |
| `tools/gen/g.py` | the generator: builds the puzzles, checks uniqueness, writes the files below |
| `Challenges/G/XX001.lean` … | one challenge per puzzle (written by the generator) |
| `Challenges/G.lean` | imports them (written by the generator) |
| `Tests/G.lean` | the kernel checks each intended solution (written by the generator) |

## The rules: `Puzzles/G/Basic.lean`

A `module` with `public import Puzzles.Grid`, then `@[expose] public section`, all in
`namespace G`. It has

1. a module doc giving the rules in plain words (numbered), the picture format of a puzzle and
   of an answer, each with a small example;
2. `structure Spec (rows cols : Nat)` (more parameters if the game needs them): the data of a
   puzzle, as functions from positions to `Option …` or `Bool`, or small lists;
3. `def Valid (s : Spec rows cols) (f : Domain → Image) : Prop`, the rules, one conjunct per rule
   with a comment. State every rule of the game, faithfully: a wrong or missing rule makes the
   challenge mean something else. Use `∀` over `Fin`s and cells, counts, and
   `Grid.Connected` / `Graph.connected` (`Puzzles/Grid.lean`) for "one connected group" or "one
   loop". Plus `instance (s) : DecidablePred (Valid s)`;
4. `abbrev puzzle (s : Spec rows cols) : Puzzle` (see Slitherlink): `Domain` and `Image` finite
   with decidable equality (`Grid.Cell rows cols`, `Bool`, `Fin n`, sums and products of these);
5. `def Spec.ofString (s : String) : Spec rows cols`, reading a picture through
   `Picture.lines s` and `Picture.get` (and `Picture.digit?`/`Picture.number?`): never another
   way of reading the string, so that `decide_picture` can make the kernel read it fast;
6. the literal builder of answers, `def <name> (s : String) : Domain → Image`, reading a
   picture the same way (`Grid.chars` may do for answers that are one character per cell);
7. `def render (f : Domain → Image) : String`, drawing an answer in the builder's format, and
   `instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩`.

Pictures: every line of a picture starts after a `|`. Cells usually sit at even positions of a
line (`2 * c`), so that signs or spaces can go between them. Write `.` for an empty cell.
Numbers above 9 use `Picture.number?` (`a` = 10, `b` = 11, …) or two-character fields: say which
in the module doc. Clues outside the grid (row and column totals) can be an extra line and an
extra column of the picture, or separate lines: choose what reads best and document it.

`decide_picture` rewrites every `Picture.lines "…"` of the goal, so a builder must not put the
picture inside a proof: build `⟨(d - 1) % n, Nat.mod_lt _ h⟩ : Fin n` in a separate function of
the number read (`ofNumber (m : Nat) : Fin n`), not inline where `m` mentions the picture.

The kernel decides `Valid` on 15×15 grids within a few seconds: keep the checks direct (no
search, no quantifying over functions or subsets), and check the tests' timings.

## The generator: `tools/gen/g.py`

Python 3 with OR-Tools CP-SAT (`from ortools.sat.python import cp_model`), using
`tools/gen/common.py`:

* build a random full solution, derive the clues, then remove clues in random order while the
  solution stays unique (`count_solutions(model, vars, 2)` must find only one; for loops and
  connectivity add lazy cuts through `reject`, as `slitherlink.py` does);
* up to 10 puzzles, rising in size and difficulty: `easy`, `normal`, `hard` (the sizes the
  site offers are a good guide; stay within what the kernel checks quickly, about 15×15 at
  most). Hard puzzles have their clues minimized; easier ones keep more (see `keep` in
  `slitherlink.py`). Say how many clues in `note`;
* deterministic (`random.Random(<fixed seed>)`), finishing in a few minutes;
* `write_game(Game(...), puzzles)` writes the challenges and the tests.

Generate the puzzles: never copy them from a website.

## Checking

    python3 tools/gen/g.py
    lake build Puzzles.G Challenges.G     # no errors, no warnings
    lake env lean Tests/G.lean            # every solution accepted, in seconds

Then break one answer in a copy of the test (in a scratch file) and check that it is rejected.
