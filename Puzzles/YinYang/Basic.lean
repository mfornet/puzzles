module
public import Puzzles.Grid

/-!
# Yin-Yang

Colour every cell black or white; some cells are given. So that

1. a given cell has its given colour;
2. the black cells form one group, connected through shared sides;
3. the white cells form one group, connected through shared sides;
4. no 2×2 block of cells is all one colour.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: `#` for a
given black cell, `o` for a given white cell, `.` for a cell not given.

    def spec : YinYang.Spec 4 4 := .ofString "
      |. . . .
      |. o . .
      |. . # .
      |. o . .
    "

## Writing an answer

`colour` reads the same layout: a `#` at a cell's position makes it black, anything else (write
`o`) white. For the puzzle above:

    colour "
      |# # # #
      |# o o #
      |# o # #
      |# o o o
    "
-/

@[expose] public section

namespace YinYang

open Grid (Cell)

/-- The given colours (`true` is black). -/
structure Spec (rows cols : Nat) where
  given : Cell rows cols → Option Bool

variable {rows cols : Nat}

/-- The rules of Yin-Yang, for the colouring `f` (`true` is black). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- A given cell has its given colour.
  (∀ k b, s.given k = some b → f k = b) ∧
  -- The black cells are all connected.
  Grid.Connected f ∧
  -- The white cells are all connected.
  Grid.Connected (fun k => !f k) ∧
  -- No 2×2 block is all one colour.
  (∀ (r : Fin rows) (c : Fin cols) (hr : r.val + 1 < rows) (hc : c.val + 1 < cols),
    ¬ (f (r, ⟨c.val + 1, hc⟩) = f (r, c) ∧ f (⟨r.val + 1, hr⟩, c) = f (r, c) ∧
      f (⟨r.val + 1, hr⟩, ⟨c.val + 1, hc⟩) = f (r, c)))

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Yin-Yang puzzle `s`. -/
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

/-- The colour of a picture character: `#` black, `o` white, anything else not given. -/
def ofChar (ch : Char) : Option Bool :=
  if ch == '#' then some true else if ch == 'o' then some false else none

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => ofChar (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The colouring drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def colour (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The colouring as a picture: `#` for a black cell, `o` for a white one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "o"

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end YinYang
