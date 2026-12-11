module
public import Puzzles.Grid
public import Mathlib.Data.Fintype.Option

/-!
# Word Search

A grid of letters and a list of words. Find every word in the grid:

1. a word is read along a straight line of consecutive cells, in one of the 8 directions
   (horizontal, vertical or diagonal, forwards or backwards), from its first letter to its last;
2. the letters of the cells along the line spell the word, and the line stays in the grid.

(On puzzle-words.com the words are scored against a dictionary; here the list of words to find
is given. The challenges are generated so that every word appears in the grid exactly once, so
that the answer is unique.)

The answer gives, for every word, its first cell and its direction:
`Fin words → Option (Cell rows cols × Fin 8)`, where the directions are numbered clockwise
from up: `0` N (up), `1` NE, `2` E (right), `3` SE, `4` S (down), `5` SW, `6` W (left), `7` NW.
`none` (a line of the answer that cannot be read) is never valid.

## Writing a puzzle

`Spec.ofString` reads the grid, one line per row with the letters at even positions (`2 c`),
then one line that is skipped (leave it empty), then the words, one per line, from the start of
the line up to the first character that is not a letter. A word is at most `max rows cols`
letters long (longer words are cut there; no longer word fits in the grid).

    def spec : WordSearch.Spec 3 3 3 := .ofString "
      |C A T
      |O X E
      |W N D
      |
      |CAT
      |COW
      |TED
    "

## Writing an answer

`places` reads one line per word, in the order of the list: the row of the first cell at
position `0`, its column at position `2` (from `0`, top left; read with `Picture.number?`:
`0`–`9`, then `a` = 10, `b` = 11, …), and the direction at positions `4`–`5` (`N`, `NE`, `E`,
`SE`, `S`, `SW`, `W` or `NW`). Anything after position `5` is ignored (the challenges write the
word there).

    places "
      |0 0 E  CAT
      |0 0 S  COW
      |0 2 S  TED
    "
-/

@[expose] public section

namespace WordSearch

open Grid (Cell)

/-- The grid of letters and the `n` words to find. -/
structure Spec (rows cols n : Nat) where
  grid : Cell rows cols → Char
  word : Fin n → List Char

variable {rows cols n : Nat}

/-- The step along direction `d` (`0` N, `1` NE, … clockwise, `7` NW): the change of row. -/
def dRow (d : Fin 8) : Int :=
  match d.val with
  | 0 => -1 | 1 => -1 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 0 | _ => -1

/-- The step along direction `d`: the change of column. -/
def dCol (d : Fin 8) : Int :=
  match d.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => -1 | 6 => -1 | _ => -1

/-- The letter at row `r`, column `c`; `none` off the grid. -/
def letterAt (s : Spec rows cols n) (r c : Int) : Option Char :=
  if h : 0 ≤ r ∧ r < rows ∧ 0 ≤ c ∧ c < cols then
    some (s.grid (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩))
  else none

/-- The letters on the line from cell `k` in direction `d` spell `w`, staying in the grid: the
letter number `t` of `w` is in the cell `t` steps from `k`. -/
def spells (s : Spec rows cols n) (k : Cell rows cols) (d : Fin 8) (w : List Char) : Bool :=
  w.zipIdx.all fun (ch, t) =>
    letterAt s ((k.1.val : Int) + t * dRow d) ((k.2.val : Int) + t * dCol d) == some ch

/-- The rules of Word Search, for the places `f` of the words (first cell and direction). -/
def Valid (s : Spec rows cols n) (f : Fin n → Option (Cell rows cols × Fin 8)) : Prop :=
  -- Every word is placed: it has a first cell and a direction.
  (∀ i, (f i).isSome = true) ∧
  -- Along that line, the letters of the grid spell the word, and the line stays in the grid.
  (∀ i, (f i).all (fun p => spells s p.1 p.2 (s.word i)) = true)

instance (s : Spec rows cols n) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Word Search puzzle `s`. -/
abbrev puzzle (s : Spec rows cols n) : Puzzle where
  Domain := Fin n
  Image := Option (Cell rows cols × Fin 8)
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols n
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols n :=
  let p := Picture.lines s
  ⟨fun k => Picture.get p k.1.val (2 * k.2.val),
   fun i => ((List.range (max rows cols)).map fun j =>
     Picture.get p (rows + 1 + i.val) j).takeWhile Char.isAlpha⟩

/-- The cell at row `r`, column `c`, if it is in the grid. -/
def cellOf (rows cols r c : Nat) : Option (Cell rows cols) :=
  if h : r < rows ∧ c < cols then some (⟨r, h.1⟩, ⟨c, h.2⟩) else none

/-- The direction written `a b` (`N`, `NE`, `E`, `SE`, `S`, `SW`, `W`, `NW`; a one-letter
direction is followed by a space), if it is one. -/
def dirOf (a b : Char) : Option (Fin 8) :=
  match a, b with
  | 'N', ' ' => some 0 | 'N', 'E' => some 1 | 'E', ' ' => some 2 | 'S', 'E' => some 3
  | 'S', ' ' => some 4 | 'S', 'W' => some 5 | 'W', ' ' => some 6 | 'N', 'W' => some 7
  | _, _ => none

/-- The name of direction `d`, two characters long. -/
def dirName (d : Fin 8) : String :=
  match d.val with
  | 0 => "N " | 1 => "NE" | 2 => "E " | 3 => "SE" | 4 => "S " | 5 => "SW" | 6 => "W " | _ => "NW"

/-- The places written in the picture `s`, one line per word (see the module doc). The literal
builder of answers. -/
def places (s : String) : Fin n → Option (Cell rows cols × Fin 8) :=
  let p := Picture.lines s
  fun i =>
    match Picture.number? (Picture.get p i.val 0), Picture.number? (Picture.get p i.val 2),
      dirOf (Picture.get p i.val 4) (Picture.get p i.val 5) with
    | some r, some c, some d => (cellOf rows cols r c).map (·, d)
    | _, _, _ => none

/-- The places as a picture (see the module doc). -/
def render (f : Fin n → Option (Cell rows cols × Fin 8)) : String :=
  "\n".intercalate <| (List.finRange n).map fun i =>
    match f i with
    | some (k, d) =>
      String.ofList [Picture.numberChar k.1.val, ' ', Picture.numberChar k.2.val, ' '] ++ dirName d
    | none => "?"

instance (s : Spec rows cols n) : Render (puzzle s) := ⟨render⟩

end WordSearch
