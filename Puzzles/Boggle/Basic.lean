module
public import Puzzles.Grid
public import Mathlib.Data.Fintype.Option

/-!
# Boggle

A grid of letters and a list of words. Trace every word through the grid:

1. a word is traced as a path of cells, one cell per letter, in order, and the cells spell the
   word;
2. consecutive cells of the path touch (share a side or a corner);
3. no cell is used twice in the path of one word (different words may share cells).

(On puzzle-words.com the words found are scored against a dictionary; here the list of words to
trace is given. The challenges are generated so that every word can be traced in exactly one
way, so that the answer is unique.)

The answer gives the path of every word: `f (i, t)` is the cell of letter `t` of word `i`
(`Fin words × Fin (rows * cols) → Option (Cell rows cols)`, no word is longer than the number
of cells), and `none` after the last letter.

## Writing a puzzle

`Spec.ofString` reads the grid, one line per row with the letters at even positions (`2 c`),
then one line that is skipped (leave it empty), then the words, one per line, from the start of
the line up to the first character that is not a letter (at most `rows * cols` letters).

    def spec : Boggle.Spec 3 3 3 := .ofString "
      |C A T
      |O D E
      |W N S
      |
      |COD
      |TEN
      |DOWN
    "

## Writing an answer

`paths` reads one line per word, in the order of the list: the cells of the path, cell `t` at
positions `3 t` (its row) and `3 t + 1` (its column), both read with `Picture.number?` (`0`–`9`,
then `a` = 10, …), from `0`, top left. The path ends at the first place that does not hold two
such characters (so the challenges write the word after the path, in capitals, two spaces on).

    paths "
      |00 10 11  COD
      |02 12 21  TEN
      |11 10 20 21  DOWN
    "
-/

@[expose] public section

namespace Boggle

open Grid (Cell)

/-- The grid of letters and the `n` words to trace. -/
structure Spec (rows cols n : Nat) where
  grid : Cell rows cols → Char
  word : Fin n → List Char

variable {rows cols n : Nat}

/-- An answer: the cell of every letter of every word (`none` after the last letter). -/
abbrev Paths (rows cols n : Nat) := Fin n × Fin (rows * cols) → Option (Cell rows cols)

/-- `|a - b|` on natural numbers. -/
def dist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- Two different cells that share a side or a corner. -/
def touches (a b : Cell rows cols) : Bool :=
  a != b && dist a.1.val b.1.val ≤ 1 && dist a.2.val b.2.val ≤ 1

/-- The path of word `i`: its cells, in order. -/
def path (f : Paths rows cols n) (i : Fin n) : List (Cell rows cols) :=
  (List.finRange (rows * cols)).filterMap fun t => f (i, t)

/-- The rules of Boggle, for the paths `f` of the words. -/
def Valid (s : Spec rows cols n) (f : Paths rows cols n) : Prop :=
  -- Every word has one cell per letter: the path is written first, then `none`.
  (∀ i (t : Fin (rows * cols)), (f (i, t)).isSome = decide (t.val < (s.word i).length)) ∧
  -- The cells of the path spell the word.
  (∀ i, (path f i).map s.grid = s.word i) ∧
  -- Consecutive cells of the path touch (by a side or a corner).
  (∀ i, ((path f i).zip (path f i).tail).all (fun p => touches p.1 p.2) = true) ∧
  -- No cell is used twice in the path of one word.
  (∀ i, (path f i).Nodup)

instance (s : Spec rows cols n) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Boggle puzzle `s`. -/
abbrev puzzle (s : Spec rows cols n) : Puzzle where
  Domain := Fin n × Fin (rows * cols)
  Image := Option (Cell rows cols)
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
   fun i => ((List.range (rows * cols)).map fun j =>
     Picture.get p (rows + 1 + i.val) j).takeWhile Char.isAlpha⟩

/-- The cell at row `r`, column `c`, if it is in the grid. -/
def cellOf (rows cols r c : Nat) : Option (Cell rows cols) :=
  if h : r < rows ∧ c < cols then some (⟨r, h.1⟩, ⟨c, h.2⟩) else none

/-- The paths written in the picture `s`, one line per word (see the module doc). The literal
builder of answers. -/
def paths (s : String) : Paths rows cols n :=
  let p := Picture.lines s
  fun (i, t) =>
    match Picture.number? (Picture.get p i.val (3 * t.val)),
      Picture.number? (Picture.get p i.val (3 * t.val + 1)) with
    | some r, some c => cellOf rows cols r c
    | _, _ => none

/-- The paths as a picture (see the module doc). -/
def render (f : Paths rows cols n) : String :=
  "\n".intercalate <| (List.finRange n).map fun i =>
    " ".intercalate <| (path f i).map fun k =>
      String.ofList [Picture.numberChar k.1.val, Picture.numberChar k.2.val]

instance (s : Spec rows cols n) : Render (puzzle s) := ⟨render⟩

end Boggle
