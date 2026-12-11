module
public import Puzzles.Grid

/-!
# Shingoki

Some cells hold a white or a black circle, maybe with a number. Draw a loop through the centres
of cells, moving between cells that share a side, so that

1. the loop is one single closed loop, with no crossings and no branches: every cell has 0 or 2
   links on it, and the cells with links are all connected along the loop (the loop need not
   visit every cell);
2. the loop passes through every circle;
3. at a white circle the loop goes straight through;
4. at a black circle the loop turns;
5. a number on a circle is the sum of the lengths of the two straight segments leaving the
   circle: the length of a segment is the number of links it covers, from the circle until the
   loop turns.

## Writing a puzzle

`Spec.ofString` reads one line per row, with three characters per cell: at position `3 c`
the circle, `o` for white, `*` for black, `.` (or anything else) for none; at position `3 c + 1`
its number, read with `Picture.number?` (`0`–`9`, then `a` = 10, `b` = 11, …), or a space (or
anything else) for no number; position `3 c + 2` is a space. A number is only read on a circle.

    def spec : Shingoki.Spec 3 3 := .ofString "
      |*4 .  .
      |.  .  o
      |.  .  *
    "

## Writing an answer

`loop` reads the loop drawn between the cells: cell `(r, c)` is at line `2 r`, position `2 c`;
a `-` at line `2 r`, position `2 c + 1` links it to its right neighbour, a `|` at line
`2 r + 1`, position `2 c` to its neighbour below. Any other character means no link; the cells
themselves are ignored, so the circles can be drawn in them (`render` writes `.` for the other
cells, and no numbers).

    loop "
      |*-.-.
      ||   |
      |. . o
      ||   |
      |.-.-*
    "
-/

@[expose] public section

namespace Shingoki

open Grid (Cell)

/-- The links between side neighbours: `.inl (r, c)` joins cell `(r, c)` to `(r, c + 1)`,
`.inr (r, c)` joins cell `(r, c)` to `(r + 1, c)`. -/
abbrev Link (rows cols : Nat) := (Fin rows × Fin (cols - 1)) ⊕ (Fin (rows - 1) × Fin cols)

/-- The colour of a circle. -/
inductive Circle
  | white
  | black
  deriving DecidableEq

/-- The circles in the cells, and the numbers on them. -/
structure Spec (rows cols : Nat) where
  circle : Cell rows cols → Option Circle
  number : Cell rows cols → Option Nat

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

/-- The number of links in a row going right from cell `(i, j)` (at most `fuel`). -/
def runRight (f : Link rows cols → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j => if right f i j then runRight f fuel i (j + 1) + 1 else 0

/-- The number of links in a row going left from cell `(i, j)` (at most `fuel`). -/
def runLeft (f : Link rows cols → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j => if left f i j then runLeft f fuel i (j - 1) + 1 else 0

/-- The number of links in a row going down from cell `(i, j)` (at most `fuel`). -/
def runDown (f : Link rows cols → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j => if down f i j then runDown f fuel (i + 1) j + 1 else 0

/-- The number of links in a row going up from cell `(i, j)` (at most `fuel`). -/
def runUp (f : Link rows cols → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j => if up f i j then runUp f fuel (i - 1) j + 1 else 0

/-- The sum of the lengths of the straight segments leaving cell `(i, j)`: the links in a row
from it in each direction (a segment has fewer than `cols` or `rows` links, so this fuel is
enough). On a cell of the loop, two of the four are the segments leaving it, the other two
are `0`. -/
def segments (f : Link rows cols → Bool) (i j : Nat) : Nat :=
  runRight f cols i j + runLeft f cols i j + runDown f rows i j + runUp f rows i j

/-- The cells linked to cell number `n` (`i * cols + j`). -/
def loopNbrs (f : Link rows cols → Bool) (n : Nat) : List Nat :=
  let i := n / cols; let j := n % cols
  (if right f i j then [n + 1] else []) ++ (if left f i j then [n - 1] else []) ++
  (if down f i j then [n + cols] else []) ++ (if up f i j then [n - cols] else [])

/-- The rules of Shingoki, for the set of links `f`. -/
def Valid (s : Spec rows cols) (f : Link rows cols → Bool) : Prop :=
  -- No dead ends, no branches: every cell has 0 or 2 links.
  (∀ (i : Fin rows) (j : Fin cols), degree f i j = 0 ∨ degree f i j = 2) ∧
  -- There is a loop, and only one: the cells on it are all connected along it.
  (∃ e, f e = true) ∧
  Graph.connected (rows * cols) (loopNbrs f) (fun n => degree f (n / cols) (n % cols) > 0)
    = true ∧
  -- The loop goes straight through every white circle.
  (∀ k : Cell rows cols, s.circle k = some .white →
    degree f k.1 k.2 = 2 ∧ straight f k.1 k.2 = true) ∧
  -- The loop turns at every black circle.
  (∀ k : Cell rows cols, s.circle k = some .black →
    degree f k.1 k.2 = 2 ∧ straight f k.1 k.2 = false) ∧
  -- A number is the sum of the lengths of the two straight segments leaving its circle.
  (∀ k n, s.number k = some n → segments f k.1 k.2 = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Shingoki puzzle `s`. -/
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
  { circle := fun k => Circle.ofChar? (Picture.get p k.1.val (3 * k.2.val))
    number := fun k =>
      if (Circle.ofChar? (Picture.get p k.1.val (3 * k.2.val))).isSome then
        Picture.number? (Picture.get p k.1.val (3 * k.2.val + 1))
      else none }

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

end Shingoki
