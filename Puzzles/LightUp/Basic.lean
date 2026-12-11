module
public import Puzzles.Grid

/-!
# Light Up

A grid has white cells and black cells, some black cells holding a number `0`–`4`. Place bulbs
in some cells so that

1. bulbs are only in white cells;
2. every white cell is lit: it holds a bulb, or a bulb shines on it. A bulb shines along its
   row and its column, in the four directions, until a black cell or the edge of the grid;
3. no bulb is shone on by another bulb;
4. a black cell with a number has exactly that many bulbs among its (up to) 4 side neighbours.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: `.` for a
white cell, `#` for a black cell without a number, a digit `0`–`4` for a black cell with that
number.

    def spec : LightUp.Spec 3 3 := .ofString "
      |. . #
      |. 2 .
      |. . .
    "

## Writing an answer

`bulbs` reads one line per row of cells, with the cells at even positions: `*` for a bulb,
anything else for no bulb (so the black cells can be drawn too).

    bulbs "
      |. * #
      |. 2 *
      |* . .
    "
-/

@[expose] public section

namespace LightUp

open Grid (Cell)

/-- The black cells and their numbers. -/
structure Spec (rows cols : Nat) where
  /-- Whether a cell is black. -/
  black : Cell rows cols → Bool
  /-- The number of a black cell, if it has one (white cells have none). -/
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Whether, going along the cells `l` in order, a bulb comes before any black cell. -/
def meetsBulb (s : Spec rows cols) (f : Cell rows cols → Bool) : List (Cell rows cols) → Bool
  | [] => false
  | k :: l => !s.black k && (f k || meetsBulb s f l)

/-- The cells of the row of `k` to its left, from the nearest. -/
def leftOf (k : Cell rows cols) : List (Cell rows cols) :=
  (((List.finRange cols).filter fun c => c.val < k.2.val).map fun c => (k.1, c)).reverse

/-- The cells of the row of `k` to its right, from the nearest. -/
def rightOf (k : Cell rows cols) : List (Cell rows cols) :=
  ((List.finRange cols).filter fun c => k.2.val < c.val).map fun c => (k.1, c)

/-- The cells of the column of `k` above it, from the nearest. -/
def above (k : Cell rows cols) : List (Cell rows cols) :=
  (((List.finRange rows).filter fun r => r.val < k.1.val).map fun r => (r, k.2)).reverse

/-- The cells of the column of `k` below it, from the nearest. -/
def below (k : Cell rows cols) : List (Cell rows cols) :=
  ((List.finRange rows).filter fun r => k.1.val < r.val).map fun r => (r, k.2)

/-- Whether a bulb (other than one in `k`) shines on cell `k`: the nearest bulb in some
direction comes before any black cell. -/
def shone (s : Spec rows cols) (f : Cell rows cols → Bool) (k : Cell rows cols) : Bool :=
  meetsBulb s f (leftOf k) || meetsBulb s f (rightOf k) ||
  meetsBulb s f (above k) || meetsBulb s f (below k)

/-- Whether the cell at row `i - 1`, column `j - 1` holds a bulb (`false` off the grid). The
shift by one lets the neighbours of a cell be written without going below `0`. -/
def bulbAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then
    f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- The number of bulbs among the (up to) 4 side neighbours of cell `k`. -/
def sideBulbs (f : Cell rows cols → Bool) (k : Cell rows cols) : Nat :=
  let i := k.1.val; let j := k.2.val
  [bulbAt f i (j + 1), bulbAt f (i + 2) (j + 1), bulbAt f (i + 1) j,
   bulbAt f (i + 1) (j + 2)].count true

/-- The rules of Light Up, for the bulbs `f` (`true` is a bulb). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Bulbs are only in white cells.
  (∀ k, f k = true → s.black k = false) ∧
  -- Every white cell is lit: it holds a bulb, or a bulb shines on it.
  (∀ k, s.black k = false → (f k || shone s f k) = true) ∧
  -- No bulb is shone on by another bulb.
  (∀ k, f k = true → shone s f k = false) ∧
  -- Every number counts the bulbs next to its black cell.
  (∀ k n, s.clue k = some n → sideBulbs f k = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Light Up puzzle `s`. -/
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

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => let ch := Picture.get p k.1.val (2 * k.2.val); ch == '#' || ch.isDigit,
   fun k => Picture.digit? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The bulbs drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def bulbs (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '*'

/-- The bulbs as a picture (see the module doc): `*` for a bulb, `.` elsewhere. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "*" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end LightUp
