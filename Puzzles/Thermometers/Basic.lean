module
public import Puzzles.Grid

/-!
# Thermometers

The grid is covered by thermometers. A thermometer is a path of cells, each sharing a side with
the next, from its bulb to its end; it may be straight or bend. Fill some cells with mercury so
that

1. in every thermometer, the filled cells are a starting segment of it, from the bulb: if a
   cell is filled, so is the cell before it (possibly no cell is filled, possibly all);
2. the number right of a row is the number of filled cells in that row, and the number below a
   column the number of filled cells in that column.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): `o` for the
bulb of a thermometer, and for every other cell an arrow showing where the mercury comes from,
that is, the direction from the cell before it into it: `>` (the cell before is on the left),
`<` (on the right), `v` (above), `^` (below). Following the arrows from a bulb draws its
thermometer. The row's number is at position `2 * cols`, right of the cells. One more line,
below the rows, holds the column numbers at even positions. Numbers are read with
`Picture.number?` (`0`–`9`, then `a` = 10, …); `.` (or nothing) is no number.

    def spec : Thermometers.Spec 3 3 := .ofString "
      |o > > 2
      |o o v 1
      |v v > 1
      |3 1 0
    "

has three thermometers: `(0,0) (0,1) (0,2) (1,2)` (bent), `(1,0) (2,0)` (straight) and
`(1,1) (2,1) (2,2)` (bent). Every cell that is not a bulb has its cell before it; a picture
should draw paths, that is, no cell is before two cells (the generated challenges do).

## Writing an answer

`mercury` reads the cells in the same format: `#` for a filled cell, anything else (write `.`)
for an empty one. The numbers may be written too, and are ignored.

    mercury "
      |# # . 2
      |# . . 1
      |# . . 1
      |3 1 0
    "
-/

@[expose] public section

namespace Thermometers

open Grid (Cell)

/-- Where the cell before a cell is: `0` none (the cell is a bulb), `1` above, `2` below,
`3` left, `4` right. -/
abbrev Before := Fin 5

/-- The thermometers, as the cell before each cell, and the numbers right of the rows and below
the columns. -/
structure Spec (rows cols : Nat) where
  /-- Where the cell before each cell is (see `Before`). -/
  before : Cell rows cols → Before
  /-- The number of filled cells in each row, if given. -/
  row : Fin rows → Option Nat
  /-- The number of filled cells in each column, if given. -/
  col : Fin cols → Option Nat

variable {rows cols : Nat}

/-- Whether the cell at row `i - 1`, column `j - 1` is filled (`false` off the grid). The shift
by one lets the neighbours of a cell be written without going below `0`. -/
def filledAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- Whether the cell before cell `k` (in its thermometer, see `Before`) is filled; `true` for a
bulb, which has none. -/
def beforeFilled (f : Cell rows cols → Bool) (k : Cell rows cols) (b : Before) : Bool :=
  let i := k.1.val + 1; let j := k.2.val + 1
  if b = 1 then filledAt f (i - 1) j
  else if b = 2 then filledAt f (i + 1) j
  else if b = 3 then filledAt f i (j - 1)
  else if b = 4 then filledAt f i (j + 1)
  else true

/-- The number of filled cells in row `r`. -/
def rowFilled (f : Cell rows cols → Bool) (r : Fin rows) : Nat :=
  (List.finRange cols).countP fun c => f (r, c)

/-- The number of filled cells in column `c`. -/
def colFilled (f : Cell rows cols → Bool) (c : Fin cols) : Nat :=
  (List.finRange rows).countP fun r => f (r, c)

/-- The rules of Thermometers, for the filled cells `f` (`true` is filled). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- The mercury of each thermometer starts at its bulb: the cell before a filled cell is
  -- filled.
  (∀ k, f k = true → beforeFilled f k (s.before k) = true) ∧
  -- The numbers count the filled cells of the rows and of the columns.
  (∀ r n, s.row r = some n → rowFilled f r = n) ∧
  (∀ c n, s.col c = some n → colFilled f c = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Thermometers puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Bool
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- Where the cell before a cell is, from its character (see the module doc). -/
def ofChar (ch : Char) : Before :=
  if ch = 'v' then 1 else if ch = '^' then 2 else if ch = '>' then 3 else if ch = '<' then 4
  else 0

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => ofChar (Picture.get p k.1.val (2 * k.2.val)),
   fun r => Picture.number? (Picture.get p r.val (2 * cols)),
   fun c => Picture.number? (Picture.get p rows (2 * c.val))⟩

/-- The filled cells drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def mercury (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The filled cells as a picture (see the module doc): `#` for a filled cell, `.` for an empty
one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Thermometers
