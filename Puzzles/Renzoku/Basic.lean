module
public import Puzzles.Grid

/-!
# Renzoku

Fill an `n × n` grid with the numbers `1`–`n` so that

1. every row contains each number exactly once;
2. every column contains each number exactly once;
3. a given number stays in its cell;
4. two side neighbours with a dot between them hold consecutive numbers (they differ by `1`);
5. two side neighbours with no dot between them do not hold consecutive numbers.

## Writing a puzzle

`Spec.ofString` reads line `2 r` for row `r`: the cells at even positions `2 c` (a digit
`1`–`9`, or `.` for an empty cell), and at position `2 c + 1` an `o` for a dot between cells
`c` and `c + 1` (a space for none). Line `2 r + 1` holds the dots between rows `r` and `r + 1`,
at the even positions `2 c`.

    def spec : Renzoku.Spec 3 := .ofString "
      |. .o.
      |o   o
      |.o. .
      |o o
      |.o.o1
    "

## Writing an answer

`grid` reads one line per row, the number of cell `c` at position `2 c` (the dots are not
written):

    grid "
      |1 3 2
      |2 1 3
      |3 2 1
    "
-/

@[expose] public section

namespace Renzoku

open Grid (Cell)

/-- The given numbers and the dots of an `n × n` puzzle. -/
structure Spec (n : Nat) where
  /-- The given numbers. -/
  given : Cell n n → Option Nat
  /-- A dot between the cell and the cell to its right. -/
  dotRight : Cell n n → Bool
  /-- A dot between the cell and the cell below it. -/
  dotDown : Cell n n → Bool

variable {n : Nat}

/-- The number in cell `(r, c)` (`f` gives `0`–`n-1` for the numbers `1`–`n`); `0` off the grid. -/
def num (f : Cell n n → Fin n) (r c : Nat) : Nat :=
  if h : r < n ∧ c < n then (f (⟨r, h.1⟩, ⟨c, h.2⟩)).val + 1 else 0

/-- Two numbers are consecutive: they differ by `1`. -/
def consecutive (a b : Nat) : Bool := a + 1 == b || b + 1 == a

/-- The rules of Renzoku, for the numbers `f` (`0`–`n-1` standing for `1`–`n`). -/
def Valid (s : Spec n) (f : Cell n n → Fin n) : Prop :=
  -- Every row contains each number exactly once.
  (∀ (r v : Fin n), ((List.finRange n).filter fun c => f (r, c) == v).length = 1) ∧
  -- Every column contains each number exactly once.
  (∀ (c v : Fin n), ((List.finRange n).filter fun r => f (r, c) == v).length = 1) ∧
  -- The given numbers stay.
  (∀ k m, s.given k = some m → (f k).val + 1 = m) ∧
  -- Side neighbours in a row are consecutive exactly when there is a dot between them.
  (∀ k : Cell n n, k.2.val + 1 < n →
    (s.dotRight k = true ↔ consecutive (num f k.1 k.2) (num f k.1 (k.2.val + 1)) = true)) ∧
  -- Side neighbours in a column are consecutive exactly when there is a dot between them.
  (∀ k : Cell n n, k.1.val + 1 < n →
    (s.dotDown k = true ↔ consecutive (num f k.1 k.2) (num f (k.1.val + 1) k.2) = true))

instance (s : Spec n) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Renzoku puzzle `s`. -/
abbrev puzzle (s : Spec n) : Puzzle where
  Domain := Cell n n
  Image := Fin n
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec n
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec n :=
  let p := Picture.lines s
  { given := fun k => Picture.digit? (Picture.get p (2 * k.1.val) (2 * k.2.val))
    dotRight := fun k => Picture.get p (2 * k.1.val) (2 * k.2.val + 1) == 'o'
    dotDown := fun k => Picture.get p (2 * k.1.val + 1) (2 * k.2.val) == 'o' }

/-- The number `m` (`1`–`n`) as a value `m - 1` of `Fin n`, taken modulo `n` (the cell `k`
shows that `n > 0`). Kept apart from `grid`, so that its proof does not mention the picture. -/
def ofNumber (k : Cell n n) (m : Nat) : Fin n := ⟨(m - 1) % n, Nat.mod_lt _ k.1.pos⟩

/-- The numbers drawn in the picture `s` (see the module doc). The literal builder of answers.
A character that is not a digit reads as `1`, and digits are taken modulo `n` (`0` reads as `n`). -/
def grid (s : String) : Cell n n → Fin n :=
  let p := Picture.lines s
  fun k => ofNumber k ((Picture.digit? (Picture.get p k.1.val (2 * k.2.val))).getD 1)

/-- The numbers as a picture (see the module doc). -/
def render (f : Cell n n → Fin n) : String :=
  "\n".intercalate <| (List.finRange n).map fun r =>
    " ".intercalate <| (List.finRange n).map fun c => toString ((f (r, c)).val + 1)

instance (s : Spec n) : Render (puzzle s) := ⟨render⟩

end Renzoku
