module
public import Puzzles.Basic
public import Puzzles.Challenge
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Helpers shared by the grid games

* `Picture`: reading a puzzle or an answer drawn as text. A picture is a string whose lines
  start after a `|` (what comes before the first `|` of a line is ignored, so the picture can
  be indented; a line without `|` is skipped). Each game says where its cells sit in the lines.
* `Graph.connected`: whether some nodes of a graph are all connected, computed by a breadth
  first search. The games that ask for one region or one loop state it with this.
* `Grid.Cell`, `Grid.adj`: cells of a rectangle and their side neighbours.
-/

@[expose] public section

namespace Picture

/-- Split a list of characters into lines, keeping of each line only what comes after its
first `|` and dropping lines without one. `cur` is the current line, reversed, or `none` while
no `|` has been seen on it. (Written by structural recursion so that the kernel computes it.) -/
def scan : List Char → Option (List Char) → List (List Char)
  | [], none => []
  | [], some cur => [cur.reverse]
  | '\n' :: l, none => scan l none
  | '\n' :: l, some cur => cur.reverse :: scan l none
  | '|' :: l, none => scan l (some [])
  | _ :: l, none => scan l none
  | ch :: l, some cur => scan l (some (ch :: cur))

/-- The lines of a picture: the characters after the first `|` of every line that has one. -/
def lines (s : String) : List (List Char) := scan s.toList none

/-- How `decide_picture` reads a picture: the kernel decodes a string literal slowly, but
checks `s = String.ofList l` against a list literal `l` cheaply (by `rfl`), and computes
`scan l none` on a list quickly. -/
theorem lines_eq (s : String) (l : List Char) (p : List (List Char)) (hs : s = String.ofList l)
    (hp : scan l none = p) : lines s = p := by
  subst hs hp; simp [lines]

/-- The character at line `i`, position `j` of a picture's lines; a space when out of range. -/
def get (p : List (List Char)) (i j : Nat) : Char :=
  ((p[i]?).bind (·[j]?)).getD ' '

/-- The value of a digit character `0`–`9`, if it is one. -/
def digit? (ch : Char) : Option Nat :=
  if ch.isDigit then some (ch.toNat - '0'.toNat) else none

/-- The value of a "number" character: `0`–`9`, then `a`–`z` for `10`–`35`. -/
def number? (ch : Char) : Option Nat :=
  if ch.isDigit then some (ch.toNat - '0'.toNat)
  else if 'a' ≤ ch ∧ ch ≤ 'z' then some (ch.toNat - 'a'.toNat + 10)
  else none

/-- The character of a number `0`–`35` (see `number?`). -/
def numberChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

end Picture

namespace Graph

/-- Breadth first search: visit the queue, adding the unvisited neighbours (`nbrs`) that are
nodes (`mem`). `fuel` bounds the number of steps. -/
def bfs (nbrs : Nat → List Nat) (mem : Nat → Bool) : Nat → List Nat → List Nat → List Nat
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | fuel + 1, x :: q, vis =>
    let new := ((nbrs x).filter fun y => mem y && !vis.contains y).eraseDups
    bfs nbrs mem fuel (q ++ new) (vis ++ new)

/-- The nodes `0 … n-1` that satisfy `mem` are all connected through `nbrs` (which should be
symmetric, and only lead to nodes `< n`). True when there is no node. -/
def connected (n : Nat) (nbrs : Nat → List Nat) (mem : Nat → Bool) : Bool :=
  let nodes := (List.range n).filter mem
  match nodes with
  | [] => true
  | x :: _ => (bfs nbrs mem (n + 1) [x] [x]).length == nodes.length

end Graph

namespace Grid

/-- A cell position `(row, column)`, from the top left, from 0. -/
abbrev Cell (rows cols : Nat) := Fin rows × Fin cols

variable {rows cols : Nat}

/-- The number of a cell, in row-major order. -/
def Cell.id (k : Cell rows cols) : Nat := k.1.val * cols + k.2.val

/-- The cell with number `n`, if there is one. -/
def ofId (rows cols n : Nat) : Option (Cell rows cols) :=
  if h : n < rows * cols then
    some (⟨n / cols, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
      ⟨n % cols, Nat.mod_lt _ (by rcases Nat.eq_zero_or_pos cols with h' | h' <;> simp_all)⟩)
  else none

/-- Two cells share a side. -/
def adj (a b : Cell rows cols) : Bool :=
  (a.1.val == b.1.val && (a.2.val + 1 == b.2.val || b.2.val + 1 == a.2.val)) ||
  (a.2.val == b.2.val && (a.1.val + 1 == b.1.val || b.1.val + 1 == a.1.val))

/-- The numbers of the cells sharing a side with cell number `n`. -/
def nbrIds (rows cols n : Nat) : List Nat :=
  let r := n / cols
  let c := n % cols
  (if r > 0 then [n - cols] else []) ++ (if r + 1 < rows then [n + cols] else []) ++
  (if c > 0 then [n - 1] else []) ++ (if c + 1 < cols then [n + 1] else [])

/-- All cells, in row-major order. -/
def all (rows cols : Nat) : List (Cell rows cols) :=
  (List.finRange rows).flatMap fun r => (List.finRange cols).map fun c => (r, c)

/-- The cells that satisfy `p` are all connected through shared sides. -/
def Connected (p : Cell rows cols → Bool) : Prop :=
  Graph.connected (rows * cols) (nbrIds rows cols) (fun n => ((ofId rows cols n).map p).getD false)
    = true

instance (p : Cell rows cols → Bool) : Decidable (Connected p) := by
  unfold Connected; infer_instance

/-- A grid of characters, one line per row, read from a picture (cell `(r, c)` at line `r`,
position `c`). Used as the literal builder of answers. -/
def chars (s : String) : Cell rows cols → Char :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val k.2.val

/-- Show a function on cells, one line per row. -/
def render (f : Cell rows cols → Char) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    String.ofList <| (List.finRange cols).map fun c => f (r, c)

end Grid
