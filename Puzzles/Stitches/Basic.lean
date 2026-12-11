module
public import Puzzles.Grid

/-!
# Stitches

The grid is divided into blocks. Sew the blocks together with stitches: a stitch joins two cells
(holes) that share a side, so that

1. the two holes of a stitch are in different blocks;
2. every hole is used by at most one stitch;
3. every two blocks that share a side are joined by exactly `per` stitches (`per` is a parameter
   of the puzzle: `1` for most puzzles, `2` for some harder ones);
4. the number right of a row is the number of holes used in that row, and the number below a
   column the number of holes used in that column.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): the letter of
the cell's block (any character but a space; a block is all the cells with the same letter, so
two blocks need two letters). The row's number is at position `2 * cols`, right of the cells.
One more line, below the rows, holds the column numbers at even positions. Numbers are read
with `Picture.number?` (`0`–`9`, then `a` = 10, …); `.` (or nothing) is no number. The number
`per` of stitches between two neighbouring blocks is the third parameter of `Spec`.

    def spec : Stitches.Spec 3 3 1 := .ofString "
      |a a b 2
      |a c b 1
      |c c b 3
      |2 2 2
    "

Here block `a` is the three cells at the top left, `b` the right column and `c` the three cells
at the bottom left: each two of them share a side, so three stitches are needed.

## Writing an answer

`stitches` reads the cells in the same format: a hole used by a stitch is drawn as an arrow
pointing at the other hole of its stitch: `^` (above), `v` (below), `<` (left), `>` (right).
Anything else is an unused cell (write the block letters, and the numbers: they are ignored).

    stitches "
      |a > < 2
      |v c b 1
      |^ > < 3
      |2 2 2
    "

Here the stitches are coded as `Fin 5`: `0` no stitch, `1` up, `2` down, `3` left, `4` right.
-/

@[expose] public section

namespace Stitches

open Grid (Cell)

/-- The blocks and the numbers right of the rows and below the columns; `per` is the number of
stitches between two neighbouring blocks. -/
structure Spec (rows cols per : Nat) where
  /-- The block of a cell: cells with the same letter are in the same block. -/
  block : Cell rows cols → Char
  /-- The number of holes used in each row, if given. -/
  row : Fin rows → Option Nat
  /-- The number of holes used in each column, if given. -/
  col : Fin cols → Option Nat

variable {rows cols per : Nat}

/-- What a cell holds: `0` no stitch, or a stitch to the cell `1` above, `2` below, `3` left,
`4` right of it. -/
abbrev Stitch := Fin 5

/-- The stitch at cell `(i, j)` (`0`, no stitch, off the grid). -/
def stitchAt (f : Cell rows cols → Stitch) (i j : Nat) : Stitch :=
  if h : i < rows ∧ j < cols then f (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

/-- The block of cell `(i, j)` (a space off the grid). -/
def blockAt (s : Spec rows cols per) (i j : Nat) : Char :=
  if h : i < rows ∧ j < cols then s.block (⟨i, h.1⟩, ⟨j, h.2⟩) else ' '

/-- The stitch `t` at cell `k` ends in the neighbour it points at, which points back at `k`. -/
def partnerOk (f : Cell rows cols → Stitch) (k : Cell rows cols) (t : Stitch) : Bool :=
  let i := k.1.val; let j := k.2.val
  if t = 1 then i > 0 && stitchAt f (i - 1) j == 2
  else if t = 2 then stitchAt f (i + 1) j == 1
  else if t = 3 then j > 0 && stitchAt f i (j - 1) == 4
  else if t = 4 then stitchAt f i (j + 1) == 3
  else true

/-- The block of the other hole of the stitch `t` at cell `k` (a space if there is none). -/
def partnerBlock (s : Spec rows cols per) (k : Cell rows cols) (t : Stitch) : Char :=
  let i := k.1.val; let j := k.2.val
  if t = 1 then (if i > 0 then blockAt s (i - 1) j else ' ')
  else if t = 2 then blockAt s (i + 1) j
  else if t = 3 then (if j > 0 then blockAt s i (j - 1) else ' ')
  else if t = 4 then blockAt s i (j + 1)
  else ' '

/-- The number of stitches between blocks `x` and `y`: every stitch is counted at its hole that
points right or down. -/
def between (s : Spec rows cols per) (f : Cell rows cols → Stitch) (x y : Char) : Nat :=
  (Grid.all rows cols).countP fun k =>
    (f k = 2 || f k = 4) &&
    let a := s.block k; let b := partnerBlock s k (f k)
    (a == x && b == y) || (a == y && b == x)

/-- The number of holes used in row `r`. -/
def rowHoles (f : Cell rows cols → Stitch) (r : Fin rows) : Nat :=
  (List.finRange cols).countP fun c => f (r, c) != 0

/-- The number of holes used in column `c`. -/
def colHoles (f : Cell rows cols → Stitch) (c : Fin cols) : Nat :=
  (List.finRange rows).countP fun r => f (r, c) != 0

/-- The rules of Stitches, for the stitches `f` (see `Stitch`). -/
def Valid (s : Spec rows cols per) (f : Cell rows cols → Stitch) : Prop :=
  -- A stitch joins two holes that share a side: the hole it points at points back. (So every
  -- hole is used by at most one stitch: a cell holds one arrow.)
  (∀ k, partnerOk f k (f k) = true) ∧
  -- The two holes of a stitch are in different blocks.
  (∀ k, f k ≠ 0 → partnerBlock s k (f k) ≠ s.block k) ∧
  -- Every two blocks that share a side (in a row, or in a column) are joined by `per` stitches.
  (∀ (r : Fin rows) (c : Fin cols), c.val + 1 < cols → blockAt s r (c.val + 1) ≠ s.block (r, c) →
    between s f (s.block (r, c)) (blockAt s r (c.val + 1)) = per) ∧
  (∀ (r : Fin rows) (c : Fin cols), r.val + 1 < rows → blockAt s (r.val + 1) c ≠ s.block (r, c) →
    between s f (s.block (r, c)) (blockAt s (r.val + 1) c) = per) ∧
  -- The numbers count the holes used in the rows and in the columns.
  (∀ r n, s.row r = some n → rowHoles f r = n) ∧
  (∀ c n, s.col c = some n → colHoles f c = n)

instance (s : Spec rows cols per) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Stitches puzzle `s`. -/
abbrev puzzle (s : Spec rows cols per) : Puzzle where
  Domain := Cell rows cols
  Image := Stitch
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols per
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols per :=
  let p := Picture.lines s
  ⟨fun k => Picture.get p k.1.val (2 * k.2.val),
   fun r => Picture.number? (Picture.get p r.val (2 * cols)),
   fun c => Picture.number? (Picture.get p rows (2 * c.val))⟩

/-- The stitch coded by a character of an answer (see the module doc). -/
def ofChar (ch : Char) : Stitch :=
  if ch = '^' then 1 else if ch = 'v' then 2 else if ch = '<' then 3 else if ch = '>' then 4
  else 0

/-- The character of a stitch (`.` for none). -/
def toChar (t : Stitch) : Char :=
  if t = 1 then '^' else if t = 2 then 'v' else if t = 3 then '<' else if t = 4 then '>'
  else '.'

/-- The stitches drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def stitches (s : String) : Cell rows cols → Stitch :=
  let p := Picture.lines s
  fun k => ofChar (Picture.get p k.1.val (2 * k.2.val))

/-- The stitches as a picture, with the blocks of `s` in the other cells (see the module doc),
without the numbers. -/
def render (s : Spec rows cols per) (f : Cell rows cols → Stitch) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c =>
      (if f (r, c) = 0 then s.block (r, c) else toChar (f (r, c))).toString

instance (s : Spec rows cols per) : Render (puzzle s) := ⟨render s⟩

end Stitches
