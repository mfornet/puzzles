module
public import Puzzles.Basic
public import Puzzles.Challenge
public import Puzzles.Packed
public import Mathlib.Data.Fintype.Prod

/-!
# Binairo+

Fill a grid with black (`1`) and white (`0`) so that

1. every row and every column has as many black cells as white ones;
2. no three consecutive cells of a row or a column have the same color;
3. two cells with `=` between them have the same color, two cells with `x` different colors;
4. the given cells keep their color.

(Unlike classic binairo, rows and columns need not be different from each other.)

A cell is black when the assignment is `true`. Rows are numbered from the top, columns from the
left, both from 0.

## Writing a puzzle

`Spec.ofString` reads a picture, one line of text per row of cells and one per row of signs
in between. Each line starts after a `|` (what comes before it is ignored, so the picture can be
indented). In a row of cells, the cells are at even positions (`0`, `1` or `.` for empty), with
the sign to the right of each cell (`=`, `x` or a space) after it. In a row of signs, the
sign below each cell is right under it:

    def spec : Binairo.Spec 6 6 := .ofString "
      |0 . 1 1 . .
      |          x
      |. . . . . .
      |=   x
      |1 . . . . .
      |...
    "

Here the cells `(0, 5)` and `(1, 5)` differ, `(1, 0)` and `(2, 0)` are equal, and so on.
-/

@[expose] public section

namespace Binairo

/-- A cell position `(row, column)`. -/
abbrev Cell (rows cols : Nat) := Fin rows × Fin cols

/-- A Binairo+ puzzle: the given cells and the signs between neighbours. -/
structure Spec (rows cols : Nat) where
  /-- The given color of a cell, if any (`true` is black). -/
  given : Cell rows cols → Option Bool
  /-- The sign between a cell and the one to its right: `some true` for `=`, `some false` for
  `x`. Ignored in the last column. -/
  right : Cell rows cols → Option Bool
  /-- The sign between a cell and the one below it, as `right`. Ignored in the last row. -/
  down : Cell rows cols → Option Bool

variable {rows cols : Nat}

/-- The number of cells of row `r` with color `v`. -/
def rowCount (f : Cell rows cols → Bool) (r : Fin rows) (v : Bool) : Nat :=
  (List.finRange cols).countP fun c => f (r, c) == v

/-- The number of cells of column `c` with color `v`. -/
def colCount (f : Cell rows cols → Bool) (c : Fin cols) (v : Bool) : Nat :=
  (List.finRange rows).countP fun r => f (r, c) == v

/-- The rules of Binairo+, for the coloring `f`. -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- The given cells keep their color.
  (∀ k v, s.given k = some v → f k = v) ∧
  -- `=` and `x` between a cell and the one to its right …
  (∀ (r : Fin rows) (c : Fin cols) (h : c.val + 1 < cols) (v : Bool),
    s.right (r, c) = some v → (f (r, c) == f (r, ⟨c.val + 1, h⟩)) = v) ∧
  -- … and the one below it.
  (∀ (r : Fin rows) (c : Fin cols) (h : r.val + 1 < rows) (v : Bool),
    s.down (r, c) = some v → (f (r, c) == f (⟨r.val + 1, h⟩, c)) = v) ∧
  -- Every row and column is half black, half white.
  (∀ r v, 2 * rowCount f r v = cols) ∧
  (∀ c v, 2 * colCount f c v = rows) ∧
  -- No three consecutive cells of a row or a column have the same color.
  (∀ (r : Fin rows) (c : Fin cols) (h : c.val + 2 < cols),
    ¬ (f (r, c) = f (r, ⟨c.val + 1, by omega⟩) ∧ f (r, ⟨c.val + 1, by omega⟩) = f (r, ⟨c.val + 2, h⟩))) ∧
  (∀ (r : Fin rows) (c : Fin cols) (h : r.val + 2 < rows),
    ¬ (f (r, c) = f (⟨r.val + 1, by omega⟩, c) ∧ f (⟨r.val + 1, by omega⟩, c) = f (⟨r.val + 2, h⟩, c)))

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Binairo+ puzzle `s`. -/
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

/-! ### Specs packed in numbers

`Spec.ofPacked` reads a spec from six bitmasks, one bit per cell (`bit`): the kernel reads a
cell with one `Nat.testBit`. `Spec.ofString` packs its picture into them. -/

/-- The bit of cell `k`, in row-major order. -/
def bit (k : Cell rows cols) : Nat := k.1.val * cols + k.2.val

theorem bit_inj {a b : Cell rows cols} (h : bit a = bit b) : a = b := by
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := a
  obtain ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩ := b
  simp only [bit] at h
  have hrr : r = r' := by
    rcases Nat.lt_trichotomy r r' with hlt | heq | hgt
    · have : r * cols + c < r' * cols + c' := by
        calc r * cols + c < (r + 1) * cols := by rw [Nat.succ_mul]; omega
          _ ≤ r' * cols := Nat.mul_le_mul_right _ hlt
          _ ≤ r' * cols + c' := by omega
      omega
    · exact heq
    · have : r' * cols + c' < r * cols + c := by
        calc r' * cols + c' < (r' + 1) * cols := by rw [Nat.succ_mul]; omega
          _ ≤ r * cols := Nat.mul_le_mul_right _ hgt
          _ ≤ r * cols + c := by omega
      omega
  subst hrr
  have : c = c' := by omega
  subst this
  rfl

/-- Six bitmasks, one bit per cell (`bit`). -/
structure Packed where
  black : Nat
  white : Nat
  /-- `=` to the right. -/
  sameRight : Nat
  /-- `x` to the right. -/
  diffRight : Nat
  /-- `=` below. -/
  sameDown : Nat
  /-- `x` below. -/
  diffDown : Nat
  deriving DecidableEq, Repr

/-- `some true` if the bit of `k` is set in `t`, `some false` if it is set in `f`. -/
def Packed.read (t f : Nat) (k : Cell rows cols) : Option Bool :=
  if t.testBit (bit k) then some true else if f.testBit (bit k) then some false else none

/-- The spec with the cells and signs of `p`. -/
def Spec.ofPacked (p : Packed) : Spec rows cols where
  given := Packed.read p.black p.white
  right := Packed.read p.sameRight p.diffRight
  down := Packed.read p.sameDown p.diffDown

/-- Character `ch` at position `col` of line `line` of a picture (see the module doc). -/
def Packed.add (rows cols line col : Nat) (ch : Char) (p : Packed) : Packed :=
  if line / 2 < rows ∧ col / 2 < cols then
    let b := 2 ^ (line / 2 * cols + col / 2)
    let isX := ch = 'x' ∨ ch = 'X' ∨ ch = '×'
    if line % 2 = 0 then
      if col % 2 = 0 then
        if ch = '1' then { p with black := p.black ||| b }
        else if ch = '0' then { p with white := p.white ||| b } else p
      else
        if ch = '=' then { p with sameRight := p.sameRight ||| b }
        else if isX then { p with diffRight := p.diffRight ||| b } else p
    else if col % 2 = 0 then
      if ch = '=' then { p with sameDown := p.sameDown ||| b }
      else if isX then { p with diffDown := p.diffDown ||| b } else p
    else p
  else p

/-- Read a picture: `line` counts the lines started with `|`, `col` the position after it. -/
def Packed.scan (rows cols : Nat) : List Char → (line col : Nat) → (inLine : Bool) → Packed →
    Packed
  | [], _, _, _, p => p
  | ch :: l, line, col, inLine, p =>
    if ch = '\n' then scan rows cols l (bif inLine then line + 1 else line) 0 false p
    else if inLine then scan rows cols l line (col + 1) true (add rows cols line col ch p)
    else if ch = '|' then scan rows cols l line 0 true p
    else scan rows cols l line col false p

/-- The bitmasks of a picture, given as its characters. -/
def Packed.ofList (rows cols : Nat) (l : List Char) : Packed :=
  scan rows cols l 0 0 false ⟨0, 0, 0, 0, 0, 0⟩

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols := .ofPacked (Packed.ofList rows cols s.toList)

/-- `Spec.ofString s` as numbers, reading the characters from a list literal `l`: the kernel
checks `s = String.ofList l` (by `rfl`) cheaply, while decoding `s.toList` is slow. -/
theorem Spec.ofString_eq (s : String) (l : List Char) (p : Packed) (hs : s = String.ofList l)
    (h : Packed.ofList rows cols l = p) : (Spec.ofString s : Spec rows cols) = .ofPacked p := by
  subst hs h
  simp [Spec.ofString]

/-! ### Writing answers -/

/-- A coloring from `rows * cols` characters in row-major order: `1` is black, anything else
white. Listed as a literal builder in `#check_answer`. -/
def grid (s : String) : Cell rows cols → Bool := fun k => s.toList[bit k]? == some '1'

/-- A coloring packed in a number: cell `k` is black when bit `bit k` is set. -/
def gridOfNat (n : Nat) : Cell rows cols → Bool := fun k => n.testBit (bit k)

theorem grid_eq (s : String) (l : List Char) (hs : s = String.ofList l) (n : Nat)
    (hn : n = Packed.bits (· == '1') l) : (grid s : Cell rows cols → Bool) = gridOfNat n := by
  subst hs hn
  funext k
  simp only [grid, gridOfNat, Packed.testBit_bits, String.toList_ofList]
  cases l[bit k]? with
  | none => simp
  | some ch => by_cases h : ch = '1' <;> simp [h]

/-- All cells, in row-major order. -/
def allCells : List (Cell rows cols) :=
  (List.finRange rows).flatMap fun r => (List.finRange cols).map fun c => (r, c)

theorem mem_allCells (k : Cell rows cols) : k ∈ allCells := by simp [allCells]

/-- A coloring as one line of `0`/`1` per row. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    String.ofList <| (List.finRange cols).map fun c => if f (r, c) then '1' else '0'

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Binairo
