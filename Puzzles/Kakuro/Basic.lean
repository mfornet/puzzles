module
public import Puzzles.Grid

/-!
# Kakuro

A grid has black cells and white cells. A run is a maximal sequence of consecutive white cells
in a row (from left to right) or in a column (from top to bottom); the black cell just before a
run (to its left for a run in a row, above it for a run in a column) holds the clue of the run.
Every run of the puzzles has at least two cells and a clue. Fill the grid so that

1. black cells stay empty;
2. every white cell holds a digit `1`–`9`;
3. the digits of a run are all different;
4. the digits of a run add up to its clue.

## Writing a puzzle

`Spec.ofString` reads one line per row, with cell `c` in a field of five characters at
positions `6 c` to `6 c + 4` (a space between fields). A white cell has `.` in the middle of its
field (position `6 c + 2`); any other character there (we write `#`) makes the cell black. A
black cell writes the clue of the run below it in the two characters before the middle
(positions `6 c` and `6 c + 1`) and the clue of the run to its right in the two characters after
it (positions `6 c + 3` and `6 c + 4`): one or two digits, spaces for no clue. So `16#9 ` is a
black cell with clue `16` below it and clue `9` to its right, ` 7#  ` one with clue `7` below
it only.

    def spec : Kakuro.Spec 4 4 := .ofString "
      |  #    3#    8#     #
      |  #7    .     .   10#
      |  #6    .     .     .
      |  #     #8    .     .
    "

## Writing an answer

`grid` reads one line per row, the digit of cell `c` at position `2 c`; any other character
(we write `#` for the black cells) stands for an empty cell:

    grid "
      |# # # #
      |# 2 5 #
      |# 1 2 3
      |# # 1 7
    "
-/

@[expose] public section

namespace Kakuro

open Grid (Cell)

/-- The black and white cells, and the clues of a puzzle. -/
structure Spec (rows cols : Nat) where
  /-- Whether a cell is white. -/
  white : Cell rows cols → Bool
  /-- The clue of the run below a black cell. -/
  down : Cell rows cols → Option Nat
  /-- The clue of the run to the right of a black cell. -/
  across : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- The run to the right of cell `k`: the white cells after it in its row, up to the first
black cell or the edge. -/
def rightRun (s : Spec rows cols) (k : Cell rows cols) : List (Cell rows cols) :=
  (((List.finRange cols).filter fun c => k.2.val < c.val).map fun c => (k.1, c)).takeWhile s.white

/-- The run below cell `k`: the white cells after it in its column, up to the first black cell
or the edge. -/
def downRun (s : Spec rows cols) (k : Cell rows cols) : List (Cell rows cols) :=
  (((List.finRange rows).filter fun r => k.1.val < r.val).map fun r => (r, k.2)).takeWhile s.white

/-- The rules of Kakuro, for the digits `f` (`0` for an empty cell). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Fin 10) : Prop :=
  -- Black cells stay empty.
  (∀ k, s.white k = false → f k = 0) ∧
  -- Every white cell holds a digit 1–9.
  (∀ k, s.white k = true → f k ≠ 0) ∧
  -- The digits of a run are all different.
  (∀ k t, s.across k = some t → ((rightRun s k).map f).Nodup) ∧
  (∀ k t, s.down k = some t → ((downRun s k).map f).Nodup) ∧
  -- The digits of a run add up to its clue.
  (∀ k t, s.across k = some t → ((rightRun s k).map fun c => (f c).val).sum = t) ∧
  (∀ k t, s.down k = some t → ((downRun s k).map fun c => (f c).val).sum = t)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Kakuro puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Fin 10
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- A number written with one or two digits `a b` (either may be a space). -/
def number2 (a b : Char) : Option Nat :=
  match Picture.digit? a, Picture.digit? b with
  | some x, some y => some (10 * x + y)
  | some x, none => some x
  | none, some y => some y
  | none, none => none

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  { white := fun k => Picture.get p k.1.val (6 * k.2.val + 2) == '.'
    down := fun k =>
      number2 (Picture.get p k.1.val (6 * k.2.val)) (Picture.get p k.1.val (6 * k.2.val + 1))
    across := fun k =>
      number2 (Picture.get p k.1.val (6 * k.2.val + 3)) (Picture.get p k.1.val (6 * k.2.val + 4)) }

/-- The digit `m` as a value of `Fin 10`, taken modulo `10`. Kept apart from `grid`, so that
its proof does not mention the picture. -/
def ofDigit (m : Nat) : Fin 10 := ⟨m % 10, Nat.mod_lt _ (by decide)⟩

/-- The digits drawn in the picture `s` (see the module doc). The literal builder of answers.
A character that is not a digit reads as `0`, an empty cell. -/
def grid (s : String) : Cell rows cols → Fin 10 :=
  let p := Picture.lines s
  fun k => ofDigit ((Picture.digit? (Picture.get p k.1.val (2 * k.2.val))).getD 0)

/-- The digits as a picture (see the module doc), `#` for an empty cell. -/
def render (f : Cell rows cols → Fin 10) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c =>
      if (f (r, c)).val = 0 then "#" else toString (f (r, c)).val

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Kakuro
