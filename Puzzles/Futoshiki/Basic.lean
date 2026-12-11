module
public import Puzzles.Grid

/-!
# Futoshiki

Fill an `n × n` grid with the numbers `1`–`n` so that

1. every row contains each number exactly once;
2. every column contains each number exactly once;
3. a given number stays in its cell;
4. an inequality sign between two side neighbours holds: `<` or `>` between a cell and the
   cell to its right, `^` or `v` between a cell and the cell below it (`^`: the upper number is
   the smaller, `v`: the upper number is the larger; the sign points at the smaller number).

## Writing a puzzle

`Spec.ofString` reads line `2 r` for row `r`: the cells at even positions `2 c` (a digit
`1`–`9`, or `.` for an empty cell), the sign between cells `c` and `c + 1` at position `2 c + 1`
(`<`, `>` or a space). Line `2 r + 1` holds the signs between rows `r` and `r + 1`, at the even
positions `2 c` (`^`, `v` or a space).

    def spec : Futoshiki.Spec 3 := .ofString "
      |. . .
      |^
      |.>. .
      |    v
      |. . 1
    "

## Writing an answer

`grid` reads one line per row, the number of cell `c` at position `2 c` (the signs are not
written):

    grid "
      |1 3 2
      |2 1 3
      |3 2 1
    "
-/

@[expose] public section

namespace Futoshiki

open Grid (Cell)

/-- The given numbers and the inequality signs of an `n × n` puzzle. -/
structure Spec (n : Nat) where
  /-- The given numbers. -/
  given : Cell n n → Option Nat
  /-- A `<` between the cell and the cell to its right. -/
  ltRight : Cell n n → Bool
  /-- A `>` between the cell and the cell to its right. -/
  gtRight : Cell n n → Bool
  /-- A `^` between the cell and the cell below it (the cell is the smaller). -/
  ltDown : Cell n n → Bool
  /-- A `v` between the cell and the cell below it (the cell is the larger). -/
  gtDown : Cell n n → Bool

variable {n : Nat}

/-- The number in cell `(r, c)` (`f` gives `0`–`n-1` for the numbers `1`–`n`); `0` off the grid. -/
def num (f : Cell n n → Fin n) (r c : Nat) : Nat :=
  if h : r < n ∧ c < n then (f (⟨r, h.1⟩, ⟨c, h.2⟩)).val + 1 else 0

/-- The rules of Futoshiki, for the numbers `f` (`0`–`n-1` standing for `1`–`n`). -/
def Valid (s : Spec n) (f : Cell n n → Fin n) : Prop :=
  -- Every row contains each number exactly once.
  (∀ (r v : Fin n), ((List.finRange n).filter fun c => f (r, c) == v).length = 1) ∧
  -- Every column contains each number exactly once.
  (∀ (c v : Fin n), ((List.finRange n).filter fun r => f (r, c) == v).length = 1) ∧
  -- The given numbers stay.
  (∀ k m, s.given k = some m → (f k).val + 1 = m) ∧
  -- The signs between side neighbours hold.
  (∀ k : Cell n n, s.ltRight k = true → num f k.1 k.2 < num f k.1 (k.2.val + 1)) ∧
  (∀ k : Cell n n, s.gtRight k = true → num f k.1 k.2 > num f k.1 (k.2.val + 1)) ∧
  (∀ k : Cell n n, s.ltDown k = true → num f k.1 k.2 < num f (k.1.val + 1) k.2) ∧
  (∀ k : Cell n n, s.gtDown k = true → num f k.1 k.2 > num f (k.1.val + 1) k.2)

instance (s : Spec n) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Futoshiki puzzle `s`. -/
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

/-- The spec drawn in the picture `s` (see the module doc). Signs pointing off the grid are
ignored. -/
def Spec.ofString (s : String) : Spec n :=
  let p := Picture.lines s
  { given := fun k => Picture.digit? (Picture.get p (2 * k.1.val) (2 * k.2.val))
    ltRight := fun k => k.2.val + 1 < n && Picture.get p (2 * k.1.val) (2 * k.2.val + 1) == '<'
    gtRight := fun k => k.2.val + 1 < n && Picture.get p (2 * k.1.val) (2 * k.2.val + 1) == '>'
    ltDown := fun k => k.1.val + 1 < n && Picture.get p (2 * k.1.val + 1) (2 * k.2.val) == '^'
    gtDown := fun k => k.1.val + 1 < n && Picture.get p (2 * k.1.val + 1) (2 * k.2.val) == 'v' }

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

end Futoshiki
