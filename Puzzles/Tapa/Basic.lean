module
public import Puzzles.Grid

/-!
# Tapa

Some cells hold a clue: a list of one to four numbers. Shade some cells so that

1. a cell with a clue is not shaded;
2. for every clue, the shaded cells among the 8 cells around it (read around the cell, as a
   cycle; cells off the grid count as unshaded) form runs of consecutive shaded cells whose
   lengths are the numbers of the clue, in some order; the clue `0` means no shaded cell
   around it;
3. the shaded cells form one group, connected through shared sides;
4. no 2×2 block of cells is all shaded.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells. Every cell has a field of 5 characters: cell
`c` starts at position `5 * c`. A clue is written as its numbers, one digit each, side by side
at the start of the field (`3`, `11`, `211`, `1111`); `.` (or anything not a digit) is a cell
without a clue.

    def spec : Tapa.Spec 4 4 := .ofString "
      |.    .    .    .
      |12   6    .    .
      |.    .    .    .
      |.    .    .    1
    "

## Writing an answer

`shade` reads the same layout: a `#` at the start of a cell's field shades it, anything else (the
clue, or `.`) leaves it unshaded. For the puzzle above:

    shade "
      |.    #    #    .
      |12   6    #    .
      |#    #    #    .
      |.    .    .    1
    "
-/

@[expose] public section

namespace Tapa

open Grid (Cell)

/-- The clues in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option (List Nat)

variable {rows cols : Nat}

/-- Whether the cell `(a - 1, b - 1)` is shaded; off the grid counts as unshaded. (Shifted by
one so that the cells around a cell of the first row or column have natural coordinates.) -/
def shadedAt (f : Cell rows cols → Bool) (a b : Nat) : Bool :=
  if h : 0 < a ∧ 0 < b ∧ a - 1 < rows ∧ b - 1 < cols then
    f (⟨a - 1, h.2.2.1⟩, ⟨b - 1, h.2.2.2⟩)
  else false

/-- Whether each of the 8 cells around cell `k` is shaded, going round from the top left
corner, clockwise. -/
def ring (f : Cell rows cols → Bool) (k : Cell rows cols) : List Bool :=
  let i := k.1.val; let j := k.2.val
  [shadedAt f i j, shadedAt f i (j + 1), shadedAt f i (j + 2), shadedAt f (i + 1) (j + 2),
    shadedAt f (i + 2) (j + 2), shadedAt f (i + 2) (j + 1), shadedAt f (i + 2) j,
    shadedAt f (i + 1) j]

/-- The lengths of the runs of `true`s in a list, read from the left; `acc` is the length of
the current run. -/
def runsFrom : List Bool → Nat → List Nat
  | [], acc => if acc = 0 then [] else [acc]
  | true :: l, acc => runsFrom l (acc + 1)
  | false :: l, acc => (if acc = 0 then [] else [acc]) ++ runsFrom l 0

/-- The lengths of the runs of `true`s in a list read as a cycle (its last element next to its
first): read from the first `false` on, round to it. -/
def cycleRuns (l : List Bool) : List Nat :=
  if l.all id then [l.length]
  else
    let i := l.findIdx (· == false)
    runsFrom (l.drop i ++ l.take i) 0

/-- The rules of Tapa, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- A cell with a clue is unshaded, and the runs of shaded cells around it are its numbers,
  -- in some order (the numbers `0` stand for no run).
  (∀ k l, s.clue k = some l → f k = false ∧ (cycleRuns (ring f k)).Perm (l.filter (· != 0))) ∧
  -- The shaded cells are all connected.
  Grid.Connected f ∧
  -- No 2×2 block is all shaded.
  (∀ (r : Fin rows) (c : Fin cols) (hr : r.val + 1 < rows) (hc : c.val + 1 < cols),
    ¬ (f (r, c) = true ∧ f (r, ⟨c.val + 1, hc⟩) = true ∧ f (⟨r.val + 1, hr⟩, c) = true ∧
      f (⟨r.val + 1, hr⟩, ⟨c.val + 1, hc⟩) = true))

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Tapa puzzle `s`. -/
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

/-- The numbers of a field of a picture: its leading digits, one number each. -/
def digits : List Char → List Nat
  | [] => []
  | ch :: l => match Picture.digit? ch with
    | some d => d :: digits l
    | none => []

/-- The clue of a field of a picture: its leading digits, if there is one. -/
def clueOf (field : List Char) : Option (List Nat) :=
  match digits field with
  | [] => none
  | l => some l

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => clueOf ((List.range 4).map fun t => Picture.get p k.1.val (5 * k.2.val + t))⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def shade (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (5 * k.2.val) == '#'

/-- The shading as a picture: `#` for a shaded cell, `.` for an unshaded one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    "    ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Tapa
