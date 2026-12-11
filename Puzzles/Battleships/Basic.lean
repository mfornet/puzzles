module
public import Puzzles.Grid

/-!
# Battleships

A fleet of ships is hidden in the grid. A ship is a straight line of consecutive cells,
horizontal or vertical (a ship of length 1 is a single cell). Find the cells of the ships, so
that

1. the ship cells form ships: the cells of each group of ship cells connected through shared
   sides lie in one row or one column;
2. ships do not touch, not even diagonally (together with rule 1: no two ship cells touch
   diagonally);
3. the ships are exactly the fleet: for each length, there are as many ships of that length as
   the fleet says;
4. the number right of a row is the number of ship cells in that row, and the number below a
   column the number of ship cells in that column;
5. the revealed cells are respected: a cell revealed as water holds no ship, a cell revealed as
   ship is a ship cell.

In `Valid`, rules 1 and 2 are the single condition that no two ship cells touch diagonally: a
connected group of cells that is not straight has a bend, and at a bend two of its cells touch
diagonally.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): `.` for an
unknown cell, `~` for a cell revealed as water, `#` for a cell revealed as a ship cell. The
row's number is at position `2 * cols`, right of the cells. The next line holds the column
numbers at even positions. The line after it is the fleet: at position `2 (L - 1)` the number of
ships of length `L` (nothing, or `.`, is none; only lengths up to the longer side of the grid
are read, as no ship can be longer). Numbers are read with `Picture.number?` (`0`–`9`, then
`a` = 10, …).

    def spec : Battleships.Spec 4 4 := .ofString "
      |. . . . 2
      |. ~ . . 1
      |# . . . 1
      |. . . . 0
      |2 1 0 1
      |2 1
    "

(the fleet: two ships of length 1, one of length 2).

## Writing an answer

`ships` reads the cells in the same format: `#` for a ship cell, anything else (write `.`) for
water. The numbers may be written too, and are ignored.

    ships "
      |# # . . 2
      |. . . # 1
      |# . . . 1
      |. . . . 0
      |2 1 0 1
    "
-/

@[expose] public section

namespace Battleships

open Grid (Cell)

/-- The numbers of ship cells of the rows and columns, the fleet and the revealed cells. -/
structure Spec (rows cols : Nat) where
  /-- The number of ship cells in each row, if given. -/
  row : Fin rows → Option Nat
  /-- The number of ship cells in each column, if given. -/
  col : Fin cols → Option Nat
  /-- `fleet L`: the number of ships of length `L`. -/
  fleet : Nat → Nat
  /-- The revealed cells: `some true` a ship cell, `some false` water. -/
  revealed : Cell rows cols → Option Bool

variable {rows cols : Nat}

/-- Whether the cell at row `i - 1`, column `j - 1` is a ship cell (`false` off the grid). The
shift by one lets the neighbours of a cell be written without going below `0`. -/
def shipAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- The number of consecutive ship cells from (shifted) cell `(i, j)` going right, at most
`fuel`. -/
def runRight (f : Cell rows cols → Bool) (i : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, j => if shipAt f i j then runRight f i fuel (j + 1) + 1 else 0

/-- The number of consecutive ship cells from (shifted) cell `(i, j)` going down, at most
`fuel`. -/
def runDown (f : Cell rows cols → Bool) (j : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i => if shipAt f i j then runDown f j fuel (i + 1) + 1 else 0

/-- Whether none of the 4 cells diagonally next to cell `k` is a ship cell. -/
def noDiagonal (f : Cell rows cols → Bool) (k : Cell rows cols) : Bool :=
  let i := k.1.val + 1; let j := k.2.val + 1
  !(shipAt f (i - 1) (j - 1) || shipAt f (i - 1) (j + 1) || shipAt f (i + 1) (j - 1) ||
    shipAt f (i + 1) (j + 1))

/-- Whether cell `k` is the first cell of a ship (its top or left end): a ship cell with no ship
cell above it or left of it. -/
def isBow (f : Cell rows cols → Bool) (k : Cell rows cols) : Bool :=
  let i := k.1.val + 1; let j := k.2.val + 1
  f k && !shipAt f (i - 1) j && !shipAt f i (j - 1)

/-- The length of the ship starting at cell `k` (the longer of its runs right and down: the
other one is `1`). -/
def shipLength (f : Cell rows cols → Bool) (k : Cell rows cols) : Nat :=
  let i := k.1.val + 1; let j := k.2.val + 1
  max (runRight f i cols j) (runDown f j rows i)

/-- The number of ships of length `L`. -/
def shipsOfLength (f : Cell rows cols → Bool) (L : Nat) : Nat :=
  (Grid.all rows cols).countP fun k => isBow f k && shipLength f k == L

/-- The number of ship cells in row `r`. -/
def rowShips (f : Cell rows cols → Bool) (r : Fin rows) : Nat :=
  (List.finRange cols).countP fun c => f (r, c)

/-- The number of ship cells in column `c`. -/
def colShips (f : Cell rows cols → Bool) (c : Fin cols) : Nat :=
  (List.finRange rows).countP fun r => f (r, c)

/-- The rules of Battleships, for the ship cells `f` (`true` is a ship cell). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Ships are straight and do not touch: no two ship cells touch diagonally.
  (∀ k, f k = true → noDiagonal f k = true) ∧
  -- The ships are the fleet: for each length (no ship is longer than the grid), as many ships
  -- of that length as the fleet says.
  (∀ L : Fin (max rows cols), shipsOfLength f (L.val + 1) = s.fleet (L.val + 1)) ∧
  -- The numbers count the ship cells of the rows and of the columns.
  (∀ r n, s.row r = some n → rowShips f r = n) ∧
  (∀ c n, s.col c = some n → colShips f c = n) ∧
  -- The revealed cells are respected.
  (∀ k b, s.revealed k = some b → f k = b)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Battleships puzzle `s`. -/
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
  ⟨fun r => Picture.number? (Picture.get p r.val (2 * cols)),
   fun c => Picture.number? (Picture.get p rows (2 * c.val)),
   fun L => (Picture.number? (Picture.get p (rows + 1) (2 * (L - 1)))).getD 0,
   fun k =>
     let ch := Picture.get p k.1.val (2 * k.2.val)
     if ch = '#' then some true else if ch = '~' then some false else none⟩

/-- The ship cells drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def ships (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The ship cells as a picture (see the module doc): `#` for a ship cell, `.` for water. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Battleships
