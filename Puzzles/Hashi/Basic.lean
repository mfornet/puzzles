module
public import Puzzles.Grid

/-!
# Hashi

Some cells are islands, each with a number from 1 to 8. Draw bridges between the islands so
that

1. a bridge joins two islands in the same row or the same column, running straight over the
   empty cells between them: it never passes over an island, so it joins two islands with no
   island between them;
2. two islands are joined by no bridge, one bridge or two bridges;
3. bridges do not cross: no empty cell has both a bridge across it and a bridge up and down it;
4. every island has as many bridges as its number;
5. all the islands are connected through bridges.

The answer is the number of bridges (`0`, `1` or `2`) on every link between two cells that
share a side. A bridge from one island to another is drawn on every link along its way, so the
rules become, cell by cell: an island has as many bridges on its four links as its number, and
an empty cell has as many bridges on its left link as on its right one, as many on its upper
link as on its lower one, and not both bridges across and up and down. Off the grid there is no
link (no bridge). So a run of links with bridges goes straight from an island, over empty cells,
to the next island on its way, with the same number of bridges all along: rules 1–4.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): a digit `1`–`8`
for an island with its number, `.` (or anything else) for an empty cell.

    def spec : Hashi.Spec 3 3 := .ofString "
      |2 . 3
      |. . .
      |. . 1
    "

## Writing an answer

`bridges` reads the links between the cells: cell `(r, c)` is at line `2 r`, position `2 c`;
at line `2 r`, position `2 c + 1` is the link to its right neighbour: `-` for one bridge, `=` for
two; at line `2 r + 1`, position `2 c` the link to its neighbour below: `|` for one bridge, `H`
for two (not `"`, which would end the string). Anything else is no bridge. The cells themselves
are ignored: write the islands' numbers there, and the bridges over the empty cells (`render`
writes `-`, `=`, `|` or `H`, or `.` for an empty cell with no bridge).

    bridges "
      |2===3
      |    |
      |. . |
      |    |
      |. . 1
    "
-/

@[expose] public section

namespace Hashi

open Grid (Cell)

/-- The links between side neighbours: `.inl (r, c)` joins cell `(r, c)` to `(r, c + 1)`,
`.inr (r, c)` joins cell `(r, c)` to `(r + 1, c)`. -/
abbrev Link (rows cols : Nat) := (Fin rows × Fin (cols - 1)) ⊕ (Fin (rows - 1) × Fin cols)

/-- The islands, with their numbers. -/
structure Spec (rows cols : Nat) where
  island : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- The bridges from cell `(i, j)` to `(i, j + 1)` (`0` off the grid). -/
def right (f : Link rows cols → Fin 3) (i j : Nat) : Nat :=
  if h : i < rows ∧ j < cols - 1 then (f (.inl (⟨i, h.1⟩, ⟨j, h.2⟩))).val else 0

/-- The bridges from cell `(i, j)` to `(i + 1, j)` (`0` off the grid). -/
def down (f : Link rows cols → Fin 3) (i j : Nat) : Nat :=
  if h : i < rows - 1 ∧ j < cols then (f (.inr (⟨i, h.1⟩, ⟨j, h.2⟩))).val else 0

/-- The bridges from cell `(i, j)` to `(i, j - 1)`. -/
def left (f : Link rows cols → Fin 3) (i j : Nat) : Nat := if j > 0 then right f i (j - 1) else 0

/-- The bridges from cell `(i, j)` to `(i - 1, j)`. -/
def up (f : Link rows cols → Fin 3) (i j : Nat) : Nat := if i > 0 then down f (i - 1) j else 0

/-- The number of bridges at cell `(i, j)`. -/
def degree (f : Link rows cols → Fin 3) (i j : Nat) : Nat :=
  right f i j + left f i j + down f i j + up f i j

/-- Whether cell number `n` (`i * cols + j`) is an island. -/
def isIsland (s : Spec rows cols) (n : Nat) : Bool :=
  match Grid.ofId rows cols n with
  | some k => (s.island k).isSome
  | none => false

/-- The cells joined to cell number `n` (`i * cols + j`) by a link with a bridge. -/
def bridgeNbrs (f : Link rows cols → Fin 3) (n : Nat) : List Nat :=
  let i := n / cols; let j := n % cols
  (if right f i j > 0 then [n + 1] else []) ++ (if left f i j > 0 then [n - 1] else []) ++
  (if down f i j > 0 then [n + cols] else []) ++ (if up f i j > 0 then [n - cols] else [])

/-- The rules of Hashi, for the bridges `f` on the links (see the module doc). -/
def Valid (s : Spec rows cols) (f : Link rows cols → Fin 3) : Prop :=
  -- Every island has as many bridges as its number.
  (∀ k n, s.island k = some n → degree f k.1 k.2 = n) ∧
  -- Over an empty cell, bridges run straight on (as many on each side), and do not cross.
  (∀ k : Cell rows cols, s.island k = none →
    left f k.1 k.2 = right f k.1 k.2 ∧ up f k.1 k.2 = down f k.1 k.2 ∧
    (left f k.1 k.2 = 0 ∨ up f k.1 k.2 = 0)) ∧
  -- All the islands are connected through bridges (with the empty cells the bridges pass over).
  Graph.connected (rows * cols) (bridgeNbrs f)
    (fun n => isIsland s n || degree f (n / cols) (n % cols) > 0) = true

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Hashi puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Link rows cols
  Image := Fin 3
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

/-- The number of bridges drawn as `ch`: `one` (`-` or `|`) is one bridge, `two` (`=` or `H`)
two, anything else none. -/
def ofChar (one two ch : Char) : Fin 3 :=
  if ch = one then 1 else if ch = two then 2 else 0

/-- The bridges drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def bridges (s : String) : Link rows cols → Fin 3 :=
  let p := Picture.lines s
  fun
  | .inl (i, j) => ofChar '-' '=' (Picture.get p (2 * i.val) (2 * j.val + 1))
  | .inr (i, j) => ofChar '|' 'H' (Picture.get p (2 * i.val + 1) (2 * j.val))

/-- The character of `n` bridges across (`vertical = false`) or up and down. -/
def bridgeChar (vertical : Bool) (n : Nat) : Char :=
  match vertical, n with
  | _, 0 => ' '
  | false, 1 => '-'
  | false, _ => '='
  | true, 1 => '|'
  | true, _ => 'H'

/-- The character of cell `(i, j)`: its island's number, or the bridges over it, or `.`. -/
def cellChar (s : Spec rows cols) (f : Link rows cols → Fin 3) (i j : Nat) : Char :=
  if h : i < rows ∧ j < cols then
    match s.island (⟨i, h.1⟩, ⟨j, h.2⟩) with
    | some n => Picture.numberChar n
    | none =>
      if right f i j > 0 then bridgeChar false (right f i j)
      else if down f i j > 0 then bridgeChar true (down f i j)
      else '.'
  else '.'

/-- The bridges as a picture, with the islands of `s` (see the module doc). -/
def render (s : Spec rows cols) (f : Link rows cols → Fin 3) : String :=
  "\n".intercalate <| (List.range (2 * rows - 1)).map fun l =>
    String.ofList <| (List.range (2 * cols - 1)).map fun x =>
      let i := l / 2; let j := x / 2
      match l % 2, x % 2 with
      | 0, 0 => cellChar s f i j
      | 0, _ => bridgeChar false (right f i j)
      | _, 0 => bridgeChar true (down f i j)
      | _, _ => ' '

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render s⟩

end Hashi
