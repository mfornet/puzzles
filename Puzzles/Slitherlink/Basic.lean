module
public import Puzzles.Grid

/-!
# Slitherlink

Draw lines between neighbouring dots of a grid so that

1. the lines form one single loop, with no crossings and no branches;
2. a number in a cell says how many of its four sides are on the loop.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a digit
`0`–`3`, or `.` for no number.

    def spec : Slitherlink.Spec 3 3 := .ofString "
      |3 . .
      |. 1 .
      |. . 2
    "

## Writing an answer

`loop` reads the loop drawn with `-` and `|` between `+` dots: line `2 i` holds the dots of
row `i` (dot `j` at position `2 j`, the side to its right at `2 j + 1`), line `2 i + 1` the
sides between rows `i` and `i + 1` (at even positions) and the cells (at odd positions, ignored,
so the numbers can be written there too).

    loop "
      |+-+-+ +
      ||3  | |
      ..."
-/

@[expose] public section

namespace Slitherlink

open Grid (Cell)

/-- The sides between dots: `.inl (i, j)` joins dot `(i, j)` to dot `(i, j + 1)`, `.inr (i, j)`
joins dot `(i, j)` to dot `(i + 1, j)`. -/
abbrev Edge (rows cols : Nat) := (Fin (rows + 1) × Fin cols) ⊕ (Fin rows × Fin (cols + 1))

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Whether the side from dot `(i, j)` to dot `(i, j + 1)` is on the loop (`false` off the grid). -/
def hor (f : Edge rows cols → Bool) (i j : Nat) : Bool :=
  if h : i < rows + 1 ∧ j < cols then f (.inl (⟨i, h.1⟩, ⟨j, h.2⟩)) else false

/-- Whether the side from dot `(i, j)` to dot `(i + 1, j)` is on the loop (`false` off the grid). -/
def ver (f : Edge rows cols → Bool) (i j : Nat) : Bool :=
  if h : i < rows ∧ j < cols + 1 then f (.inr (⟨i, h.1⟩, ⟨j, h.2⟩)) else false

/-- The number of sides of cell `k` on the loop. -/
def around (f : Edge rows cols → Bool) (k : Cell rows cols) : Nat :=
  let i := k.1.val; let j := k.2.val
  [hor f i j, hor f (i + 1) j, ver f i j, ver f i (j + 1)].count true

/-- The number of loop sides at dot `(i, j)`. -/
def degree (f : Edge rows cols → Bool) (i j : Nat) : Nat :=
  [hor f i j, hor f i (j - 1) && j > 0, ver f i j, ver f (i - 1) j && i > 0].count true

/-- The dots joined to dot number `n` (`i * (cols + 1) + j`) by a side on the loop. -/
def loopNbrs (f : Edge rows cols → Bool) (n : Nat) : List Nat :=
  let i := n / (cols + 1); let j := n % (cols + 1)
  (if hor f i j then [n + 1] else []) ++ (if j > 0 && hor f i (j - 1) then [n - 1] else []) ++
  (if ver f i j then [n + cols + 1] else []) ++
  (if i > 0 && ver f (i - 1) j then [n - (cols + 1)] else [])

/-- The rules of Slitherlink, for the set of sides `f`. -/
def Valid (s : Spec rows cols) (f : Edge rows cols → Bool) : Prop :=
  -- Every number counts the sides of its cell on the loop.
  (∀ k n, s.clue k = some n → around f k = n) ∧
  -- No dead ends, no branches: every dot has 0 or 2 sides on the loop.
  (∀ (i : Fin (rows + 1)) (j : Fin (cols + 1)), degree f i j = 0 ∨ degree f i j = 2) ∧
  -- There is a loop, and only one: the dots on it are all connected along it.
  (∃ e, f e = true) ∧
  Graph.connected ((rows + 1) * (cols + 1)) (loopNbrs f)
    (fun n => degree f (n / (cols + 1)) (n % (cols + 1)) > 0) = true

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Slitherlink puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Edge rows cols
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
  ⟨fun k => Picture.digit? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The loop drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def loop (s : String) : Edge rows cols → Bool :=
  let p := Picture.lines s
  fun
  | .inl (i, j) => Picture.get p (2 * i.val) (2 * j.val + 1) == '-'
  | .inr (i, j) => Picture.get p (2 * i.val + 1) (2 * j.val) == '|'

/-- The loop as a picture (see the module doc). -/
def render (f : Edge rows cols → Bool) : String :=
  "\n".intercalate <| (List.range (2 * rows + 1)).map fun l =>
    String.ofList <| (List.range (2 * cols + 1)).map fun x =>
      let i := l / 2; let j := x / 2
      match l % 2, x % 2 with
      | 0, 0 => '+'
      | 0, _ => if hor f i j then '-' else ' '
      | _, 0 => if ver f i j then '|' else ' '
      | _, _ => ' '

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Slitherlink
