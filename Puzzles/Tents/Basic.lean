module
public import Puzzles.Grid

/-!
# Tents

Some cells of the grid hold trees. Place tents in some of the other cells, and tie each tent to
a tree, so that

1. tents are only in cells without a tree;
2. every tent is tied to a tree next to it (sharing a side with its cell);
3. every tree has exactly one tent tied to it (so tents and trees are paired one to one);
4. no two tents touch, not even diagonally;
5. the number right of a row is the number of tents in that row, and the number below a column
   the number of tents in that column.

The answer says, for each tent, which of its neighbours is its tree: the pairing is part of the
answer, and rules 2 and 3 check it directly. (The challenges are generated so that both the
tents and their pairing with the trees are unique.)

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): `T` for a
tree, `.` for an empty cell. The row's number is at position `2 * cols`, right of the cells.
One more line, below the rows, holds the column numbers at even positions. Numbers are read
with `Picture.number?` (`0`–`9`, then `a` = 10, …); `.` (or nothing) is no number.

    def spec : Tents.Spec 3 4 := .ofString "
      |T . . . 2
      |. . . T 0
      |. T . . 1
      |0 1 1 1
    "

## Writing an answer

`tents` reads the cells in the same format: a tent is drawn as an arrow pointing at its tree:
`^` (the tree is above), `v` (below), `<` (left), `>` (right). Anything else is no tent (write
the trees `T` and the numbers too: they are ignored).

    tents "
      |T < . v 2
      |. . . T 0
      |. T < . 1
      |0 1 1 1
    "

Here the tents are coded as `Fin 5`: `0` no tent, `1` up, `2` down, `3` left, `4` right.
-/

@[expose] public section

namespace Tents

open Grid (Cell)

/-- The trees and the numbers right of the rows and below the columns. -/
structure Spec (rows cols : Nat) where
  /-- Whether a cell holds a tree. -/
  tree : Cell rows cols → Bool
  /-- The number of tents in each row, if given. -/
  row : Fin rows → Option Nat
  /-- The number of tents in each column, if given. -/
  col : Fin cols → Option Nat

variable {rows cols : Nat}

/-- What a cell holds: `0` no tent, or a tent tied to the tree `1` above, `2` below, `3` left,
`4` right of it. -/
abbrev Tent := Fin 5

/-- The tent at row `i - 1`, column `j - 1` (`0`, no tent, off the grid). The shift by one lets
the neighbours of a cell be written without going below `0`. -/
def tentAt (f : Cell rows cols → Tent) (i j : Nat) : Tent :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else 0

/-- Whether the cell at row `i - 1`, column `j - 1` holds a tree (`false` off the grid). -/
def treeAt (s : Spec rows cols) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then s.tree (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- Whether the tent `t` in cell `k` is tied to a tree: the neighbour it points at is a tree. -/
def tiedToTree (s : Spec rows cols) (k : Cell rows cols) (t : Tent) : Bool :=
  let i := k.1.val + 1; let j := k.2.val + 1
  if t = 1 then treeAt s (i - 1) j
  else if t = 2 then treeAt s (i + 1) j
  else if t = 3 then treeAt s i (j - 1)
  else if t = 4 then treeAt s i (j + 1)
  else false

/-- The number of tents tied to the tree in cell `k`: the neighbours pointing at it. -/
def tiedTents (f : Cell rows cols → Tent) (k : Cell rows cols) : Nat :=
  let i := k.1.val + 1; let j := k.2.val + 1
  [tentAt f (i - 1) j == 2, tentAt f (i + 1) j == 1, tentAt f i (j - 1) == 4,
   tentAt f i (j + 1) == 3].count true

/-- Whether none of the (up to) 8 cells around cell `k` holds a tent. -/
def aloneAt (f : Cell rows cols → Tent) (k : Cell rows cols) : Bool :=
  let i := k.1.val + 1; let j := k.2.val + 1
  [tentAt f (i - 1) (j - 1), tentAt f (i - 1) j, tentAt f (i - 1) (j + 1), tentAt f i (j - 1),
   tentAt f i (j + 1), tentAt f (i + 1) (j - 1), tentAt f (i + 1) j,
   tentAt f (i + 1) (j + 1)].all (· == 0)

/-- The number of tents in row `r`. -/
def rowTents (f : Cell rows cols → Tent) (r : Fin rows) : Nat :=
  (List.finRange cols).countP fun c => f (r, c) != 0

/-- The number of tents in column `c`. -/
def colTents (f : Cell rows cols → Tent) (c : Fin cols) : Nat :=
  (List.finRange rows).countP fun r => f (r, c) != 0

/-- The rules of Tents, for the tents `f` (see `Tent`). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Tent) : Prop :=
  -- Tents are only in cells without a tree.
  (∀ k, s.tree k = true → f k = 0) ∧
  -- Every tent is tied to a tree next to it.
  (∀ k, f k ≠ 0 → tiedToTree s k (f k) = true) ∧
  -- Every tree has exactly one tent tied to it.
  (∀ k, s.tree k = true → tiedTents f k = 1) ∧
  -- No two tents touch, not even diagonally.
  (∀ k, f k ≠ 0 → aloneAt f k = true) ∧
  -- The numbers count the tents of the rows and of the columns.
  (∀ r n, s.row r = some n → rowTents f r = n) ∧
  (∀ c n, s.col c = some n → colTents f c = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Tents puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Tent
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => Picture.get p k.1.val (2 * k.2.val) == 'T',
   fun r => Picture.number? (Picture.get p r.val (2 * cols)),
   fun c => Picture.number? (Picture.get p rows (2 * c.val))⟩

/-- The tent coded by a character of an answer (see the module doc). -/
def ofChar (ch : Char) : Tent :=
  if ch = '^' then 1 else if ch = 'v' then 2 else if ch = '<' then 3 else if ch = '>' then 4
  else 0

/-- The character of a tent (`.` for no tent). -/
def toChar (t : Tent) : Char :=
  if t = 1 then '^' else if t = 2 then 'v' else if t = 3 then '<' else if t = 4 then '>'
  else '.'

/-- The tents drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def tents (s : String) : Cell rows cols → Tent :=
  let p := Picture.lines s
  fun k => ofChar (Picture.get p k.1.val (2 * k.2.val))

/-- The tents as a picture (see the module doc), without the trees and the numbers. -/
def render (f : Cell rows cols → Tent) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => (toChar (f (r, c))).toString

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Tents
