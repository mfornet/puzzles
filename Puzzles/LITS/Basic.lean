module
public import Puzzles.Grid

/-!
# LITS

A grid is divided into regions. Shade some cells so that

1. every region holds exactly four shaded cells;
2. the four shaded cells of a region form an L, I, T or S tetromino: they are side-connected,
   and not a 2×2 square (the O);
3. two tetrominoes of the same shape in different regions do not share a side (a tetromino
   turned or flipped has the same shape: S and Z are one shape, and so are L and J);
4. all the shaded cells are side-connected;
5. no 2×2 block of cells is fully shaded.

The shape of a region (rules 2 and 3) is found by moving its shaded cells to the top left
corner (`normalize`) and comparing them with the five tetrominoes `base` turned and flipped in
the 8 ways of `symmetries`; four shaded cells that match none of them are not a tetromino.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a letter
naming the region of the cell (`a`–`z`, then `A`–`Z`). A region is the set of cells with the
same letter; in the challenges every region is side-connected.

    def spec : LITS.Spec 4 4 := .ofString "
      |a a b b
      |a a b b
      |a c c b
      |c c c c
    "

## Writing an answer

`shading` reads one line per row of cells, with the cells at even positions: `#` for a shaded
cell, anything else (write `.`) for an unshaded one.

    shading "
      |# # . #
      |# . # #
      |# . . #
      |# # # #
    "

(This only shows the format: it is not a solution of the puzzle above.)
-/

@[expose] public section

namespace LITS

open Grid (Cell)

/-- The regions of a puzzle. -/
structure Spec (rows cols : Nat) where
  /-- The name of the region of a cell: cells with the same name are in the same region. -/
  region : Cell rows cols → Char

/-- The five tetrominoes. -/
inductive Shape
  | L | I | T | S | O
  deriving DecidableEq, Repr

/-- Each tetromino in one position, as (row, column) offsets in the 4×4 box at the top left:

    L  #.    I  #    T  ###    S  .##    O  ##
       #.       #       .#.       ##.       ##
       ##       #
                #
-/
def base : Shape → List (Nat × Nat)
  | .L => [(0, 0), (1, 0), (2, 0), (2, 1)]
  | .I => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | .T => [(0, 0), (0, 1), (0, 2), (1, 1)]
  | .S => [(0, 1), (0, 2), (1, 0), (1, 1)]
  | .O => [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- The 8 ways to turn and flip the 4×4 box at the top left (the symmetries of a square). -/
def symmetries : List (Nat × Nat → Nat × Nat) :=
  [fun (r, c) => (r, c), fun (r, c) => (r, 3 - c), fun (r, c) => (3 - r, c),
   fun (r, c) => (3 - r, 3 - c), fun (r, c) => (c, r), fun (r, c) => (c, 3 - r),
   fun (r, c) => (3 - c, r), fun (r, c) => (3 - c, 3 - r)]

/-- Cells moved to the top left corner: the smallest row and the smallest column become `0`. -/
def normalize (l : List (Nat × Nat)) : List (Nat × Nat) :=
  let r0 := ((l.map Prod.fst).min?).getD 0
  let c0 := ((l.map Prod.snd).min?).getD 0
  l.map fun (r, c) => (r - r0, c - c0)

/-- Two lists of distinct cells hold the same cells. -/
def sameCells (l m : List (Nat × Nat)) : Bool :=
  l.length == m.length && l.all (m.contains ·) && m.all (l.contains ·)

/-- The cells `l` are tetromino `t`, turned or flipped in some way and moved anywhere. -/
def isShape (l : List (Nat × Nat)) (t : Shape) : Bool :=
  symmetries.any fun g => sameCells (normalize l) (normalize ((base t).map g))

/-- The tetromino the cells `l` form, if they form one. -/
def shapeOf (l : List (Nat × Nat)) : Option Shape :=
  [Shape.L, .I, .T, .S, .O].find? (isShape l)

variable {rows cols : Nat}

/-- The shaded cells of the region of cell `a`, as (row, column) pairs. -/
def regionShaded (s : Spec rows cols) (f : Cell rows cols → Bool) (a : Cell rows cols) :
    List (Nat × Nat) :=
  ((Grid.all rows cols).filter fun b => s.region b == s.region a && f b).map
    fun b => (b.1.val, b.2.val)

/-- The tetromino of the region of cell `a`, if its shaded cells form one. -/
def shape (s : Spec rows cols) (f : Cell rows cols → Bool) (a : Cell rows cols) : Option Shape :=
  shapeOf (regionShaded s f a)

/-- Whether the cell at row `i - 1`, column `j - 1` is shaded (`false` off the grid). The
shift by one lets the neighbours of a cell be written without going below `0`. -/
def shadedAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then
    f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- The rules of LITS, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Every region holds exactly four shaded cells (the region of every cell).
  (∀ a, (regionShaded s f a).length = 4) ∧
  -- They form an L, I, T or S tetromino.
  (∀ a, shape s f a ∈ [some .L, some .I, some .T, some .S]) ∧
  -- Two tetrominoes of the same shape in different regions do not share a side.
  (∀ a b, Grid.adj a b = true → f a = true → f b = true → s.region a ≠ s.region b →
    shape s f a ≠ shape s f b) ∧
  -- All the shaded cells are side-connected.
  Grid.Connected f ∧
  -- No 2×2 block is fully shaded (the block with top left cell `(r, c)`).
  (∀ (r : Fin rows) (c : Fin cols),
    (shadedAt f (r.val + 1) (c.val + 1) && shadedAt f (r.val + 2) (c.val + 1) &&
      shadedAt f (r.val + 1) (c.val + 2) && shadedAt f (r.val + 2) (c.val + 2)) = false)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The LITS puzzle `s`. -/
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

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun a => Picture.get p a.1.val (2 * a.2.val)⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def shading (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun a => Picture.get p a.1.val (2 * a.2.val) == '#'

/-- The shading as a picture (see the module doc): `#` for a shaded cell, `.` elsewhere. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end LITS
