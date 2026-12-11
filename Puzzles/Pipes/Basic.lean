module
public import Puzzles.Grid

/-!
# Pipes

Every cell of the grid holds a pipe tile with one, two or three openings: an end, a straight, a
corner or a T (no crosses). The tiles are given turned some way. Turn each tile (by 0, 90, 180
or 270 degrees) so that

1. every opening of a tile faces an opening of the neighbouring tile: no opening faces the
   border of the grid (the grid does not wrap around) or a closed side of a tile;
2. all the tiles form one connected network;
3. the network has no closed loop.

The answer is the set of links between neighbouring cells that the pipes make: two cells sharing
a side are linked when their openings face each other. Rule 1 then says that the openings of
every turned tile are exactly its links, so the answer must give, at every cell, the openings of
a turn of the tile given there (the tile turned is not asked for: a straight turned by 180
degrees, say, makes the same links). Rule 2 says that the cells are connected through the
links, and rule 3, given rule 2, that there is one link fewer than there are cells.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`), each drawn as
a box-drawing character showing its openings:

* an end: `╵` (open upwards), `╶` (to the right), `╷` (downwards), `╴` (to the left);
* a straight: `│`, `─`;
* a corner: `└` (up and right), `┌` (right and down), `┐` (down and left), `┘` (left and up);
* a T: `├` (all but left), `┬` (all but up), `┤` (all but right), `┴` (all but down).

Any other character is a tile with no opening (which no answer fits).

    def spec : Pipes.Spec 2 3 := .ofString "
      |└ ┬ ╶
      |╴ ┌ ╷
    "

## Writing an answer

`links` reads the links: cell `(r, c)` is at line `2 r`, position `2 c`; a `─` (or `-`) at
line `2 r`, position `2 c + 1` links it to its right neighbour, a `│` (or `|`) at line `2 r + 1`,
position `2 c` to its neighbour below. Any other character means no link. The cells themselves
are ignored: `render` draws the turned tiles there. For the puzzle above:

    links "
      |┌─┬─╴
      |│ │
      |╵ └─╴
    "

(The corner at the top left is turned by 90 degrees, the T by none, the end at the top right by
180, the end at the bottom left by 90, the other corner by 270 and the last end by 90.)
-/

@[expose] public section

namespace Pipes

open Grid (Cell)

/-- The links between side neighbours: `.inl (r, c)` joins cell `(r, c)` to `(r, c + 1)`,
`.inr (r, c)` joins cell `(r, c)` to `(r + 1, c)`. -/
abbrev Link (rows cols : Nat) := (Fin rows × Fin (cols - 1)) ⊕ (Fin (rows - 1) × Fin cols)

/-- The openings of a tile: up, right, down, left. -/
abbrev Openings := Bool × Bool × Bool × Bool

/-- The openings of a tile turned a quarter clockwise: what was open to the left is now open
upwards, and so on. -/
def Openings.turn : Openings → Openings
  | (u, r, d, l) => (l, u, r, d)

/-- The openings of the tiles, as given. -/
structure Spec (rows cols : Nat) where
  tile : Cell rows cols → Openings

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

/-- The links of cell `(i, j)`, as openings: up, right, down, left. -/
def linksAt (f : Link rows cols → Bool) (i j : Nat) : Openings :=
  (up f i j, right f i j, down f i j, left f i j)

/-- The cells linked to cell number `n` (`i * cols + j`). -/
def linkNbrs (f : Link rows cols → Bool) (n : Nat) : List Nat :=
  let i := n / cols; let j := n % cols
  (if right f i j then [n + 1] else []) ++ (if left f i j then [n - 1] else []) ++
  (if down f i j then [n + cols] else []) ++ (if up f i j then [n - cols] else [])

/-- The number of links. -/
def linkCount (f : Link rows cols → Bool) : Nat :=
  ((Grid.all rows cols).map fun k =>
    (if right f k.1 k.2 then 1 else 0) + (if down f k.1 k.2 then 1 else 0)).sum

/-- The rules of Pipes, for the links `f` (see the module doc). -/
def Valid (s : Spec rows cols) (f : Link rows cols → Bool) : Prop :=
  -- Every opening faces an opening: the links of every cell are the openings of its tile,
  -- turned by 0, 90, 180 or 270 degrees.
  (∀ k : Cell rows cols, let t := s.tile k
    linksAt f k.1 k.2 ∈ [t, t.turn, t.turn.turn, t.turn.turn.turn]) ∧
  -- All the tiles form one connected network.
  Graph.connected (rows * cols) (linkNbrs f) (fun _ => true) = true ∧
  -- No closed loop: a connected network of all the cells has a loop exactly when it has as many
  -- links as cells, or more.
  linkCount f + 1 = rows * cols

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Pipes puzzle `s`. -/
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

/-- The openings of the tile drawn as `ch` (see the module doc). -/
def ofChar (ch : Char) : Openings :=
  if ch = '╵' then (true, false, false, false)
  else if ch = '╶' then (false, true, false, false)
  else if ch = '╷' then (false, false, true, false)
  else if ch = '╴' then (false, false, false, true)
  else if ch = '│' then (true, false, true, false)
  else if ch = '─' then (false, true, false, true)
  else if ch = '└' then (true, true, false, false)
  else if ch = '┌' then (false, true, true, false)
  else if ch = '┐' then (false, false, true, true)
  else if ch = '┘' then (true, false, false, true)
  else if ch = '├' then (true, true, true, false)
  else if ch = '┬' then (false, true, true, true)
  else if ch = '┤' then (true, false, true, true)
  else if ch = '┴' then (true, true, false, true)
  else (false, false, false, false)

/-- The character drawing a tile with openings `o` (`·` for no opening, `┼` for all four). -/
def toChar (o : Openings) : Char :=
  match o with
  | (true, false, false, false) => '╵'
  | (false, true, false, false) => '╶'
  | (false, false, true, false) => '╷'
  | (false, false, false, true) => '╴'
  | (true, false, true, false) => '│'
  | (false, true, false, true) => '─'
  | (true, true, false, false) => '└'
  | (false, true, true, false) => '┌'
  | (false, false, true, true) => '┐'
  | (true, false, false, true) => '┘'
  | (true, true, true, false) => '├'
  | (false, true, true, true) => '┬'
  | (true, false, true, true) => '┤'
  | (true, true, false, true) => '┴'
  | (true, true, true, true) => '┼'
  | (false, false, false, false) => '·'

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => ofChar (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The links drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def links (s : String) : Link rows cols → Bool :=
  let p := Picture.lines s
  fun
  | .inl (i, j) => let ch := Picture.get p (2 * i.val) (2 * j.val + 1); ch = '─' || ch = '-'
  | .inr (i, j) => let ch := Picture.get p (2 * i.val + 1) (2 * j.val); ch = '│' || ch = '|'

/-- The links as a picture, with the turned tiles in the cells (see the module doc). -/
def render (f : Link rows cols → Bool) : String :=
  "\n".intercalate <| (List.range (2 * rows - 1)).map fun l =>
    String.ofList <| (List.range (2 * cols - 1)).map fun x =>
      let i := l / 2; let j := x / 2
      match l % 2, x % 2 with
      | 0, 0 => toChar (linksAt f i j)
      | 0, _ => if right f i j then '─' else ' '
      | _, 0 => if down f i j then '│' else ' '
      | _, _ => ' '

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Pipes
