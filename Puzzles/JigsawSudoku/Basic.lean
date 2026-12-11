module
public import Puzzles.Grid

/-!
# Jigsaw Sudoku

An `n × n` grid is divided into `n` irregular regions of `n` side-connected cells each. Fill the
grid with the numbers `1`–`n` so that

1. every row contains each number exactly once;
2. every column contains each number exactly once;
3. every region contains each number exactly once;
4. a given number stays in its cell.

## Writing a puzzle

`Spec.ofString` reads one line per row, in two blocks side by side. The left block holds the
numbers: cell `c` at position `2 c`, a digit `1`–`9` for a given number or `.` for an empty
cell. The right block holds the regions: cell `c` at position `2 (n + 1) + 2 c` (so three
spaces separate the blocks), a letter `a`, `b`, … naming the region of the cell (the `n`
regions are `a` to the `n`-th letter).

    def spec : JigsawSudoku.Spec 4 := .ofString "
      |1 . . .   a a a b
      |. 4 . .   c a b b
      |. . . 2   c c d b
      |. . 2 .   c d d d
    "

## Writing an answer

`grid` reads one line per row, the number of cell `c` at position `2 c` (the regions are not
written):

    grid "
      |1 2 3 4
      |2 4 1 3
      |3 1 4 2
      |4 3 2 1
    "
-/

@[expose] public section

namespace JigsawSudoku

open Grid (Cell)

/-- The given numbers and the regions of an `n × n` puzzle. -/
structure Spec (n : Nat) where
  /-- The given numbers. -/
  given : Cell n n → Option Nat
  /-- The region of each cell, `0`–`n-1` (the letters `a`, `b`, …). -/
  region : Cell n n → Nat

variable {n : Nat}

/-- The rules of Jigsaw Sudoku, for the numbers `f` (`0`–`n-1` standing for `1`–`n`). -/
def Valid (s : Spec n) (f : Cell n n → Fin n) : Prop :=
  -- Every row contains each number exactly once.
  (∀ (r v : Fin n), ((List.finRange n).filter fun c => f (r, c) == v).length = 1) ∧
  -- Every column contains each number exactly once.
  (∀ (c v : Fin n), ((List.finRange n).filter fun r => f (r, c) == v).length = 1) ∧
  -- Every region contains each number exactly once.
  (∀ (g v : Fin n), ((Grid.all n n).filter fun k => s.region k == g.val && f k == v).length = 1) ∧
  -- The given numbers stay.
  (∀ k m, s.given k = some m → (f k).val + 1 = m)

instance (s : Spec n) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Jigsaw Sudoku puzzle `s`. -/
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
  { given := fun k => Picture.digit? (Picture.get p k.1.val (2 * k.2.val))
    region := fun k => (Picture.get p k.1.val (2 * (n + 1) + 2 * k.2.val)).toNat - 'a'.toNat }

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

end JigsawSudoku
