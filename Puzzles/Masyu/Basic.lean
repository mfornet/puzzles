module
public import Puzzles.Grid

/-!
# Masyu

Some cells hold a white or a black circle. Draw a loop through the centres of cells, moving
between cells that share a side, so that

1. the loop is one single closed loop, with no crossings and no branches: every cell has 0 or 2
   links on it, and the cells with links are all connected along the loop (the loop need not
   visit every cell);
2. the loop passes through every circle;
3. at a white circle the loop goes straight through, and it turns in at least one of the two
   cells just before and after the circle on the loop;
4. at a black circle the loop turns, and it goes straight through both cells just before and
   after the circle on the loop.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): `o` for a
white circle, `*` for a black circle, `.` (or anything else) for no circle.

    def spec : Masyu.Spec 3 3 := .ofString "
      |* . .
      |. . o
      |. . .
    "

## Writing an answer

`loop` reads the loop drawn between the cells: cell `(r, c)` is at line `2 r`, position `2 c`;
a `-` at line `2 r`, position `2 c + 1` links it to its right neighbour, a `|` at line
`2 r + 1`, position `2 c` to its neighbour below. Any other character means no link; the cells
themselves are ignored, so the circles can be drawn in them (`render` writes `.` for the other
cells).

    loop "
      |*-.-.
      ||   |
      |. . o
      ||   |
      |.-.-.
    "
-/

@[expose] public section

namespace Masyu

open Grid (Cell)

/-- The links between side neighbours: `.inl (r, c)` joins cell `(r, c)` to `(r, c + 1)`,
`.inr (r, c)` joins cell `(r, c)` to `(r + 1, c)`. -/
abbrev Link (rows cols : Nat) := (Fin rows × Fin (cols - 1)) ⊕ (Fin (rows - 1) × Fin cols)

/-- The colour of a circle. -/
inductive Circle
  | white
  | black
  deriving DecidableEq

/-- The circles in the cells. -/
structure Spec (rows cols : Nat) where
  circle : Cell rows cols → Option Circle

variable {rows cols : Nat}

/-- Whether cell `(i, j)` is linked to `(i, j + 1)` (`false` off the grid). -/
def right (f : Link rows cols → Bool) (i j : Nat) : Bool :=
  if h : i < rows ∧ j < cols - 1 then f (.inl (⟨i, h.1⟩, ⟨j, h.2⟩)) else false

/-- Whether cell `(i, j)` is linked to `(i + 1, j)` (`false` off the grid). -/
def down (f : Link rows cols → Bool) (i j : Nat) : Bool :=
  if h : i < rows - 1 ∧ j < cols then f (.inr (⟨i, h.1⟩, ⟨j, h.2⟩)) else false

/-- Whether cell `(i, j)` is linked to `(i, j - 1)`. -/
def left (f : Link rows cols → Bool) (i j : Nat) : Bool := j > 0 && right f i (j - 1)

/-- Whether cell `(i, j)` is linked to `(i - 1, j)`. -/
def up (f : Link rows cols → Bool) (i j : Nat) : Bool := i > 0 && down f (i - 1) j

/-- The number of links at cell `(i, j)`. -/
def degree (f : Link rows cols → Bool) (i j : Nat) : Nat :=
  [right f i j, left f i j, down f i j, up f i j].count true

/-- The loop goes straight through cell `(i, j)`. -/
def straight (f : Link rows cols → Bool) (i j : Nat) : Bool :=
  (left f i j && right f i j) || (up f i j && down f i j)

/-- The loop turns at cell `(i, j)`: it passes through it, not straight. -/
def turns (f : Link rows cols → Bool) (i j : Nat) : Bool :=
  degree f i j == 2 && !straight f i j

/-- The rule of a white circle at `(i, j)`: the loop goes straight through it, and turns in
the cell before or the cell after it (left or right of it if it goes across, above or below it
if it goes up and down). -/
def whiteOk (f : Link rows cols → Bool) (i j : Nat) : Bool :=
  degree f i j == 2 &&
  ((left f i j && right f i j && (turns f i (j - 1) || turns f i (j + 1))) ||
   (up f i j && down f i j && (turns f (i - 1) j || turns f (i + 1) j)))

/-- The rule of a black circle at `(i, j)`: the loop turns at it, and goes straight on in the
two cells next to it on the loop (each link of the circle is followed by one more link in the
same direction). -/
def blackOk (f : Link rows cols → Bool) (i j : Nat) : Bool :=
  turns f i j &&
  (!right f i j || right f i (j + 1)) && (!left f i j || left f i (j - 1)) &&
  (!down f i j || down f (i + 1) j) && (!up f i j || up f (i - 1) j)

/-- The cells linked to cell number `n` (`i * cols + j`). -/
def loopNbrs (f : Link rows cols → Bool) (n : Nat) : List Nat :=
  let i := n / cols; let j := n % cols
  (if right f i j then [n + 1] else []) ++ (if left f i j then [n - 1] else []) ++
  (if down f i j then [n + cols] else []) ++ (if up f i j then [n - cols] else [])

/-- The rules of Masyu, for the set of links `f`. -/
def Valid (s : Spec rows cols) (f : Link rows cols → Bool) : Prop :=
  -- No dead ends, no branches: every cell has 0 or 2 links.
  (∀ (i : Fin rows) (j : Fin cols), degree f i j = 0 ∨ degree f i j = 2) ∧
  -- There is a loop, and only one: the cells on it are all connected along it.
  (∃ e, f e = true) ∧
  Graph.connected (rows * cols) (loopNbrs f) (fun n => degree f (n / cols) (n % cols) > 0)
    = true ∧
  -- The loop goes through every white circle, straight, turning just before or after it.
  (∀ k : Cell rows cols, s.circle k = some .white → whiteOk f k.1 k.2 = true) ∧
  -- The loop goes through every black circle, turning, straight just before and after it.
  (∀ k : Cell rows cols, s.circle k = some .black → blackOk f k.1 k.2 = true)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Masyu puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Link rows cols
  Image := Bool
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The circle written as `ch` (see the module doc). -/
def Circle.ofChar? (ch : Char) : Option Circle :=
  if ch == 'o' then some .white else if ch == '*' then some .black else none

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => Circle.ofChar? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The loop drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def loop (s : String) : Link rows cols → Bool :=
  let p := Picture.lines s
  fun
  | .inl (i, j) => Picture.get p (2 * i.val) (2 * j.val + 1) == '-'
  | .inr (i, j) => Picture.get p (2 * i.val + 1) (2 * j.val) == '|'

/-- The character of a cell: its circle, or `.`. -/
def cellChar (s : Spec rows cols) (i j : Nat) : Char :=
  if h : i < rows ∧ j < cols then
    match s.circle (⟨i, h.1⟩, ⟨j, h.2⟩) with
    | some .white => 'o'
    | some .black => '*'
    | none => '.'
  else '.'

/-- The loop as a picture, with the circles of `s` (see the module doc). -/
def render (s : Spec rows cols) (f : Link rows cols → Bool) : String :=
  "\n".intercalate <| (List.range (2 * rows - 1)).map fun l =>
    String.ofList <| (List.range (2 * cols - 1)).map fun x =>
      let i := l / 2; let j := x / 2
      match l % 2, x % 2 with
      | 0, 0 => cellChar s i j
      | 0, _ => if right f i j then '-' else ' '
      | _, 0 => if down f i j then '|' else ' '
      | _, _ => ' '

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render s⟩

end Masyu
