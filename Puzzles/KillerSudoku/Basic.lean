module
public import Puzzles.Grid

/-!
# Killer Sudoku

A sudoku of size `n = br * bc`: an `n × n` grid divided into boxes of `br` rows and `bc`
columns (the classic `9 × 9` grid has `br = bc = 3`; a `6 × 6` grid has boxes of `2` rows and
`3` columns, `br = 2`, `bc = 3`). Its cells are also grouped into cages, each with a sum. Fill
the grid with the numbers `1`–`n` so that

1. every row contains each number exactly once;
2. every column contains each number exactly once;
3. every box contains each number exactly once;
4. the numbers of a cage are all different;
5. the numbers of a cage add up to its sum;
6. a given number (if any) stays in its cell.

## Writing a puzzle

`Spec.ofString` reads one line per row (lines `0` to `n - 1`), with cell `c` at position
`2 c`: a letter (`a`–`z`, `A`–`Z`) naming the cage of the cell. All the cells with the same
letter form one cage. Given numbers, if any, go in a second block to the right, cell `c` at
position `2 (n + 1) + 2 c` (three spaces after the cages): a digit, or `.` for no given; the
block can be left out when there are no givens. The lines after the grid list the sums, as
entries `x=12` (the letter of the cage, `=`, its sum in one or two digits) separated by spaces,
any number of entries per line.

    def spec : KillerSudoku.Spec 2 2 := .ofString "
      |a b b c
      |a a c c
      |d e e f
      |g h h h
      |a=6 b=6 c=8 d=1
      |e=6 f=3 g=4 h=6
    "

## Writing an answer

`grid` reads one line per row, the number of cell `c` at position `2 c` (the cages are not
written):

    grid "
      |3 4 2 1
      |2 1 3 4
      |1 2 4 3
      |4 3 1 2
    "
-/

@[expose] public section

namespace KillerSudoku

open Grid (Cell)

/-- The cells of a puzzle with boxes of `br` rows and `bc` columns. -/
abbrev Pos (br bc : Nat) := Cell (br * bc) (br * bc)

/-- The cages, their sums and the given numbers of a puzzle with boxes of `br` rows and `bc`
columns. -/
structure Spec (br bc : Nat) where
  /-- The given numbers. -/
  given : Pos br bc → Option Nat
  /-- The letter of the cage of each cell. -/
  cage : Pos br bc → Char
  /-- The sums of the cages: `(letter, sum)`. -/
  sums : List (Char × Nat)

variable {br bc : Nat}

/-- The number of the box of a cell: boxes are numbered in row-major order, `br` of them in a
row of boxes. -/
def box (k : Pos br bc) : Nat := k.1.val / br * br + k.2.val / bc

/-- The sum of the numbers in the cage with letter `x` (`f` gives `0`–`n-1` for `1`–`n`). -/
def cageTotal (s : Spec br bc) (f : Pos br bc → Fin (br * bc)) (x : Char) : Nat :=
  (((Grid.all (br * bc) (br * bc)).filter fun k => s.cage k == x).map fun k => (f k).val + 1).sum

/-- The rules of Killer Sudoku, for the numbers `f` (`0`–`n-1` standing for `1`–`n`). -/
def Valid (s : Spec br bc) (f : Pos br bc → Fin (br * bc)) : Prop :=
  -- Every row contains each number exactly once.
  (∀ (r v : Fin (br * bc)),
    ((List.finRange (br * bc)).filter fun c => f (r, c) == v).length = 1) ∧
  -- Every column contains each number exactly once.
  (∀ (c v : Fin (br * bc)),
    ((List.finRange (br * bc)).filter fun r => f (r, c) == v).length = 1) ∧
  -- Every box contains each number exactly once.
  (∀ (b v : Fin (br * bc)),
    ((Grid.all (br * bc) (br * bc)).filter fun k => box k == b.val && f k == v).length = 1) ∧
  -- The numbers of a cage are all different.
  (∀ a b : Pos br bc, s.cage a = s.cage b → a ≠ b → f a ≠ f b) ∧
  -- The numbers of a cage add up to its sum.
  (∀ e ∈ s.sums, cageTotal s f e.1 = e.2) ∧
  -- The given numbers stay.
  (∀ k m, s.given k = some m → (f k).val + 1 = m)

instance (s : Spec br bc) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Killer Sudoku puzzle `s`. -/
abbrev puzzle (s : Spec br bc) : Puzzle where
  Domain := Pos br bc
  Image := Fin (br * bc)
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec br bc
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- A number written with one or two digits `a b` (`b` may be a space). -/
def number2 (a b : Char) : Option Nat :=
  match Picture.digit? a, Picture.digit? b with
  | some x, some y => some (10 * x + y)
  | some x, none => some x
  | none, _ => none

/-- The entries `x=12` of the lines of `p` from line `start` on (see the module doc). -/
def readSums (p : List (List Char)) (start : Nat) : List (Char × Nat) :=
  (List.range (p.length - start)).flatMap fun i =>
    (List.range (p.getD (start + i) []).length).filterMap fun j =>
      if Picture.get p (start + i) (j + 1) == '=' then
        (number2 (Picture.get p (start + i) (j + 2)) (Picture.get p (start + i) (j + 3))).map
          fun t => (Picture.get p (start + i) j, t)
      else none

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec br bc :=
  let p := Picture.lines s
  { given := fun k => Picture.digit? (Picture.get p k.1.val (2 * (br * bc + 1) + 2 * k.2.val))
    cage := fun k => Picture.get p k.1.val (2 * k.2.val)
    sums := readSums p (br * bc) }

/-- The number `m` (`1`–`n`) as a value `m - 1` of `Fin n`, taken modulo `n` (the cell `k`
shows that `n > 0`). Kept apart from `grid`, so that its proof does not mention the picture. -/
def ofNumber (k : Pos br bc) (m : Nat) : Fin (br * bc) := ⟨(m - 1) % (br * bc), Nat.mod_lt _ k.1.pos⟩

/-- The numbers drawn in the picture `s` (see the module doc). The literal builder of answers.
A character that is not a digit reads as `1`, and digits are taken modulo `n` (`0` reads as `n`). -/
def grid (s : String) : Pos br bc → Fin (br * bc) :=
  let p := Picture.lines s
  fun k => ofNumber k ((Picture.digit? (Picture.get p k.1.val (2 * k.2.val))).getD 1)

/-- The numbers as a picture (see the module doc). -/
def render (f : Pos br bc → Fin (br * bc)) : String :=
  "\n".intercalate <| (List.finRange (br * bc)).map fun r =>
    " ".intercalate <| (List.finRange (br * bc)).map fun c => toString ((f (r, c)).val + 1)

instance (s : Spec br bc) : Render (puzzle s) := ⟨render⟩

end KillerSudoku
