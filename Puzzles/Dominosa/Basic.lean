module
public import Puzzles.Grid

/-!
# Dominosa

A grid of `n + 1` rows and `n + 2` columns holds numbers from `0` to `n`. Divide it into
dominoes (two cells sharing a side) so that

1. every cell is in exactly one domino;
2. every pair of numbers `{a, b}` with `0 ≤ a ≤ b ≤ n` is on exactly one domino (there are
   `(n + 1) (n + 2) / 2` such pairs, as many as dominoes).

Here the grid is `Spec rows cols` and the numbers go from `0` to `rows - 1` (the challenges have
`cols = rows + 1`).

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`), read with
`Picture.number?` (`0`–`9`, then `a` = 10, `b` = 11, …).

    def spec : Dominosa.Spec 3 4 := .ofString "
      |1 0 2 1
      |0 2 2 2
      |0 1 1 0
    "

## Writing an answer

`dominoes` reads one line per row, with the cells at even positions: each cell says where the
other cell of its domino is, `^` above, `v` below, `<` left, `>` right (anything else reads as
`^`). For the puzzle above (dominoes `1-0`, `2-1`, `0-0`, `2-2`, `2-0`, `1-1`):

    dominoes "
      |> < > <
      |v > < v
      |^ > < ^
    "

Here the directions are coded as `Fin 4`: `0` up, `1` down, `2` left, `3` right.
-/

@[expose] public section

namespace Dominosa

open Grid (Cell)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  num : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Where the other cell of a cell's domino is: `0` up, `1` down, `2` left, `3` right. -/
abbrev Dir := Fin 4

/-- The cell next to `k` in direction `d`, if it is in the grid. -/
def step (k : Cell rows cols) (d : Dir) : Option (Cell rows cols) :=
  let i := k.1.val; let j := k.2.val
  if d = 0 then (if h : 0 < i then some (⟨i - 1, by omega⟩, k.2) else none)
  else if d = 1 then (if h : i + 1 < rows then some (⟨i + 1, h⟩, k.2) else none)
  else if d = 2 then (if h : 0 < j then some (k.1, ⟨j - 1, by omega⟩) else none)
  else (if h : j + 1 < cols then some (k.1, ⟨j + 1, h⟩) else none)

/-- The other cell of the domino of cell `k`, if `f` points into the grid. -/
def partner (f : Cell rows cols → Dir) (k : Cell rows cols) : Option (Cell rows cols) :=
  step k (f k)

/-- Whether cell `k` is in a domino: `f` points from `k` to a cell of the grid that points back
to `k`. -/
def paired (f : Cell rows cols → Dir) (k : Cell rows cols) : Bool :=
  match partner f k with
  | none => false
  | some k' => partner f k' == some k

/-- The number of dominoes with the numbers `a` and `b` (in either order). Each domino is counted
at its top or left cell, the one pointing down or right. -/
def dominoesWith (s : Spec rows cols) (f : Cell rows cols → Dir) (a b : Nat) : Nat :=
  (Grid.all rows cols).countP fun k =>
    (f k == 1 || f k == 3) &&
    match partner f k with
    | none => false
    | some k' => (s.num k == some a && s.num k' == some b) ||
        (s.num k == some b && s.num k' == some a)

/-- The rules of Dominosa, for the dominoes `f` (see `Dir`). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Dir) : Prop :=
  -- The cells are cut into dominoes: every cell points to a neighbour that points back.
  (∀ k, paired f k = true) ∧
  -- Every pair of numbers `a ≤ b` from `0` to `rows - 1` is on exactly one domino.
  (∀ a b : Fin rows, a ≤ b → dominoesWith s f a b = 1)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Dominosa puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Dir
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
  ⟨fun k => Picture.number? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The direction drawn by a character of an answer (see the module doc). -/
def ofChar (ch : Char) : Dir :=
  if ch = 'v' then 1 else if ch = '<' then 2 else if ch = '>' then 3 else 0

/-- The character of a direction. -/
def toChar (d : Dir) : Char :=
  if d = 1 then 'v' else if d = 2 then '<' else if d = 3 then '>' else '^'

/-- The dominoes drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def dominoes (s : String) : Cell rows cols → Dir :=
  let p := Picture.lines s
  fun k => ofChar (Picture.get p k.1.val (2 * k.2.val))

/-- The dominoes as a picture (see the module doc). -/
def render (f : Cell rows cols → Dir) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => (toChar (f (r, c))).toString

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Dominosa
