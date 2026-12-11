module
public import Puzzles.Grid

/-!
# Shakashaka

Some cells of the grid are black, and some black cells hold a number. Put a black triangle in
some of the white cells: half of the cell, cut along a diagonal, with its right angle at one of
the four corners of the cell. Then

1. black cells hold no triangle;
2. a number says how many of the (up to four) cells sharing a side with its cell hold a
   triangle;
3. every white area (the parts of the grid left white, connected through the sides of the cells
   and across the cells' white parts) is a rectangle: either with sides along the grid lines, or
   turned by 45°.

## How rule 3 is checked

Rule 3 is checked at every grid point (a corner of the cells, the border included), looking only
at the four cells around it. The lines from a grid point along the cell sides and the cells'
diagonals cut the area around it into 8 *sectors* of 45°, two in each of the four cells. Near
the point, each sector is all white or all black: both sectors of a black cell, or of a cell off
the grid, are black; both of an empty white cell are white; a triangle with its right angle at
the point blackens both, one with its right angle at the opposite corner neither, and one with
its right angle at another corner (its long side then ends at the point) blackens the sector on
the side of that corner. Two consecutive white sectors are in the same white area (they share a
side or a half-diagonal). The rule (`cornerOk`): **every run of consecutive white sectors around
the point has length 2 or 4, unless all 8 sectors are white.** That is: wherever a white area
meets a grid point, its angle there is 90° (a corner of the area), 180° (a point on a straight
side) or 360° (a point inside it); never 45°, 135°, 225°, 270° or 315°.

Why this is rule 3. The outline of a white area is made of cell sides and diagonals, and bends
only at grid points. If every white area is a rectangle, its angles at grid points are 90°
(corners), 180° (sides) and 360° (inside), and two white areas meet at a point only through
black sectors (otherwise they would be one area); so the rule holds. Conversely, assume the
rule. Walk along the outline of a white area, keeping the area on the left; where the area
touches itself at a point (two runs of white sectors at one point), take each run on its own,
so that the outline is made of closed walks. The rule says that the walk turns left by 90° at a
corner and goes straight on elsewhere: it never turns right. A closed walk that never turns
right turns left by 360° in all (one that goes around a hole of the area, with the area outside
it, would turn right by 360° in all), so it is the outer outline, the area has no hole, and the
outline turns exactly four times by 90°. Its sides then go in four directions in turn, the
opposite ones as long as each other since the walk closes: it is a rectangle, and the area is
that rectangle.

This was also checked by computer (`python3 tools/gen/shakashaka.py --check`): on every grid of
at most 6 cells (each cell black, empty, or one of the four triangles), on 100 000 random grids
up to 6×6, and on 18 000 grids one or two cells away from generated 7×7 solutions, the rule
holds at every grid point exactly when every white area is a rectangle (a group of white
quarter-cells whose area is that of its bounding box, either along the grid or turned by 45°).
The generator checks every solution against that direct test too.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): `.` for a
white cell, `#` for a black cell without a number, a digit `0`–`4` for a black cell with that
number.

    def spec : Shakashaka.Spec 4 4 := .ofString "
      |. . . 1
      |. . . .
      |. . . .
      |. . . 2
    "

## Writing an answer

`triangles` reads the same layout: a triangle is drawn by the character of its shape, with its
right angle at the top left `◤` (U+25E4), top right `◥` (U+25E5), bottom right `◢` (U+25E2) or
bottom left `◣` (U+25E3) corner. Anything else (`.`, and the black cells copied from the puzzle)
is no triangle. For the puzzle above:

    triangles "
      |◤ ◥ . 1
      |◣ ◢ ◤ ◥
      |. ◤ . ◢
      |. ◣ ◢ 2
    "

Here the triangles are coded as `Fin 5`: `0` no triangle, then the corner of the right angle:
`1` top left, `2` top right, `3` bottom right, `4` bottom left.
-/

@[expose] public section

namespace Shakashaka

open Grid (Cell)

/-- The black cells and their numbers. -/
structure Spec (rows cols : Nat) where
  /-- Whether a cell is black. -/
  black : Cell rows cols → Bool
  /-- The number in a (black) cell, if any. -/
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- What a cell holds: `0` no triangle, or a triangle with its right angle at the corner `1`
top left, `2` top right, `3` bottom right, `4` bottom left (clockwise). -/
abbrev Tri := Fin 5

/-- The cell at row `i - 1`, column `j - 1`: `none` if it is black or off the grid, else what it
holds. The shift by one lets the cells around a point be written without going below `0`. -/
def whiteAt (s : Spec rows cols) (f : Cell rows cols → Tri) (i j : Nat) : Option Tri :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then
    let k : Cell rows cols := (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
    if s.black k then none else some (f k)
  else none

/-- Whether the two sectors of a cell at its corner `q` (`1`–`4`, as in `Tri`) are white, in
clockwise order around the point. The first lies towards the next corner clockwise, `q % 4 + 1`,
the second towards the previous one, `(q + 2) % 4 + 1`. A triangle blackens the sectors on the
side of its right angle (see the module doc). -/
def sectors (o : Option Tri) (q : Nat) : List Bool :=
  match o with
  | none => [false, false]
  | some t => [t.val != q && t.val != q % 4 + 1, t.val != q && t.val != (q + 2) % 4 + 1]

/-- The 8 sectors around grid point `(i, j)`, clockwise from the right: those of the cells to its
bottom right (whose top left corner, `1`, it is), bottom left (`2`), top left (`3`) and top right
(`4`). `true` is white. -/
def around (s : Spec rows cols) (f : Cell rows cols → Tri) (i j : Nat) : List Bool :=
  sectors (whiteAt s f (i + 1) (j + 1)) 1 ++ sectors (whiteAt s f (i + 1) j) 2 ++
  sectors (whiteAt s f i j) 3 ++ sectors (whiteAt s f i (j + 1)) 4

/-- The length of the run of white sectors starting at sector `k` (around, from `k` on). -/
def runFrom (w : List Bool) (k : Nat) : Nat :=
  (((List.range 8).map fun d => w.getD ((k + d) % 8) false).takeWhile id).length

/-- The rule at a grid point, for its 8 sectors `w`: every run of white sectors (starting at a
white sector after a black one) has length 2 or 4, unless all are white. -/
def cornerOk (w : List Bool) : Bool :=
  w.all id || (List.range 8).all fun k =>
    !(w.getD k false && !w.getD ((k + 7) % 8) false) || runFrom w k == 2 || runFrom w k == 4

/-- The number of cells sharing a side with cell `k` that hold a triangle. -/
def triangles4 (s : Spec rows cols) (f : Cell rows cols → Tri) (k : Cell rows cols) : Nat :=
  let i := k.1.val + 1; let j := k.2.val + 1
  [whiteAt s f (i - 1) j, whiteAt s f (i + 1) j, whiteAt s f i (j - 1),
   whiteAt s f i (j + 1)].countP fun o => o.isSome && o != some 0

/-- The rules of Shakashaka, for the triangles `f` (see `Tri`). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Tri) : Prop :=
  -- Black cells hold no triangle.
  (∀ k, s.black k = true → f k = 0) ∧
  -- Every number counts the triangles in the cells next to its cell.
  (∀ k n, s.clue k = some n → triangles4 s f k = n) ∧
  -- Every white area is a rectangle: checked at every grid point (see the module doc).
  (∀ (i : Fin (rows + 1)) (j : Fin (cols + 1)), cornerOk (around s f i j) = true)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Shakashaka puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Tri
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

/-- The triangle drawn by a character of an answer (see the module doc). -/
def ofChar (ch : Char) : Tri :=
  if ch = '◤' then 1 else if ch = '◥' then 2 else if ch = '◢' then 3 else if ch = '◣' then 4
  else 0

/-- The character of a triangle (`.` for none). -/
def toChar (t : Tri) : Char :=
  if t = 1 then '◤' else if t = 2 then '◥' else if t = 3 then '◢' else if t = 4 then '◣'
  else '.'

/-- The triangles drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def triangles (s : String) : Cell rows cols → Tri :=
  let p := Picture.lines s
  fun k => ofChar (Picture.get p k.1.val (2 * k.2.val))

/-- The triangles as a picture (see the module doc), without the black cells. -/
def render (f : Cell rows cols → Tri) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => (toChar (f (r, c))).toString

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Shakashaka
