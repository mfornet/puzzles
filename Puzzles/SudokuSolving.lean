module
public import Puzzles.SudokuExactCover

/-!
# Solving a sudoku step by step

A human-style way to prove that a sudoku has a unique solution. The state is a set of
`Marks`: for some `(cell, digit)` items we know that every solution has the item on, or
off. Each step adds marks; when every item is marked, the marks are the solution.

The goal while solving is `Solving c m f`: knowing the marks `m`, show that `f` is the
unique solution. `f` is left open until the end: the tactics `sudoku_start` and
`sudoku_finish` (in `Puzzles.SudokuTactics`) fill it in from the marks.

Steps: `Solving.clues` (applied by `sudoku_start`) and `Solving.cells`.

While solving, the goal is shown as the board of marks (`Marks.board`): a decided cell
shows its digit, any other cell shows notes, with `·` for the digits marked off.
-/

@[expose] public section

namespace Sudoku

/-- What is known so far: `m i = some v` means every solution sets item `i` to `v`. -/
abbrev Marks := Cell × Digit → Option Bool

/-- Nothing known yet. -/
def Marks.empty : Marks := fun _ => none

/-- Every solution (in exact-cover form) agrees with the marks. -/
def Knows (c : Clues) (m : Marks) : Prop :=
  ∀ g, (cover c).toPuzzle.is_valid g → ∀ i v, m i = some v → g i = v

/-- The goal while solving: knowing `m`, show that `f` is the unique solution. -/
def Solving (c : Clues) (m : Marks) (f : Cell → Digit) : Prop :=
  Knows c m → (Claim.unique f : Claim (puzzle c)).Holds

/-- Start solving with nothing known. -/
theorem Solving.start {c : Clues} {f : Cell → Digit} (h : Solving c Marks.empty f) :
    (Claim.unique f : Claim (puzzle c)).Holds :=
  h fun _ _ _ _ h => by simp [Marks.empty] at h

/-! ### Steps -/

/-- Mark every clue `(k, d)` on. -/
def markClues (c : Clues) (m : Marks) : Marks :=
  fun i => if c i.1 = some i.2 then some true else m i

/-- Step: clues are on. -/
theorem Solving.clues {c : Clues} {m : Marks} {f : Cell → Digit}
    (h : Solving c (markClues c m) f) : Solving c m f := fun hk => h fun g hg i v hi => by
  unfold markClues at hi
  split at hi
  · cases hi
    exact clue_on hg ‹_›
  · exact hk g hg i v hi

/-- Mark off every other digit of a cell that has a digit marked on. -/
def markCells (m : Marks) : Marks :=
  fun i => if ∃ d', d' ≠ i.2 ∧ m (i.1, d') = some true then some false else m i

/-- Step: a cell that holds `d'` holds no other digit. -/
theorem Solving.cells {c : Clues} {m : Marks} {f : Cell → Digit}
    (h : Solving c (markCells m) f) : Solving c m f := fun hk => h fun g hg i v hi => by
  unfold markCells at hi
  split at hi
  · rename_i hex
    cases hi
    obtain ⟨d', hne, hd'⟩ := hex
    exact ExactCover.eliminate hg (.cell i.1) (i := (i.1, d')) (j := i)
      (by simp [Con.covers]) (by simp [Con.covers]) (fun h => hne (congrArg Prod.snd h))
      (hk g hg _ _ hd')
  · exact hk g hg i v hi

/-! ### Finishing -/

/-- The marks are a complete, valid grid `f`: it is the unique solution. Both hypotheses
close with `decide +kernel`. -/
theorem Solving.finish {c : Clues} {m : Marks} {f : Cell → Digit}
    (hm : ∀ i, m i = some (oneHotGrid f i)) (hv : Valid c f) : Solving c m f := fun hk =>
  (toExactCover c).holds_of_map (.unique f)
    ⟨satisfies_of_valid hv, fun g hg => funext fun i => hk g hg i _ (hm i)⟩

/-- 81 characters, row-major: the digit marked on in each cell, `.` if none is. -/
def Marks.render (m : Marks) : String :=
  String.ofList <| (List.finRange 9).flatMap fun r => (List.finRange 9).map fun col =>
    match (List.finRange 9).find? fun d => m ((r, col), d) == some true with
    | some d => Char.ofNat ('1'.toNat + d.val)
    | none => '.'

/-! ### Display -/

/-- 729 characters, item `(cell, digit)` in row-major order: `1` on, `0` off, `?` unknown.
Read by the panel in `Puzzles.SudokuWidget`. -/
def Marks.encode (m : Marks) : String :=
  String.ofList <| (List.finRange 9).flatMap fun r => (List.finRange 9).flatMap fun x =>
    (List.finRange 9).map fun d => match m ((r, x), d) with
      | some true => '1' | some false => '0' | none => '?'

/-- The digit of cell `k` if it is decided: one digit on, every other digit off. -/
def Marks.decided (m : Marks) (k : Cell) : Option Digit :=
  match (List.finRange 9).filter (fun d => m (k, d) == some true) with
  | [d] => if (List.finRange 9).all (fun d' => d' == d || m (k, d') == some false)
           then some d else none
  | _ => none

/-- Cell `k` as three lines of three characters: the digit alone if decided, otherwise
notes, with `·` for the digits marked off. -/
def Marks.cellLines (m : Marks) (k : Cell) : List String :=
  match m.decided k with
  | some d => ["   ", s!" {d.val + 1} ", "   "]
  | none => (List.finRange 3).map fun r => String.ofList <| (List.finRange 3).map fun x =>
      let d : Digit := ⟨r.val * 3 + x.val, by omega⟩
      if m (k, d) == some false then '·' else Char.ofNat ('1'.toNat + d.val)

/-- The whole board, one line of text per line of the picture. -/
def Marks.board (m : Marks) : String :=
  let cellRow (r : Fin 9) : List String := (List.finRange 3).map fun line =>
    " ┃ ".intercalate <| (List.finRange 3).map fun b =>
      " ".intercalate <| (List.finRange 3).map fun i =>
        (m.cellLines (r, ⟨b.val * 3 + i.val, by omega⟩)).getD line.val "???"
  let gap := "".pushn ' ' 12 ++ "┃" ++ "".pushn ' ' 13 ++ "┃"
  let sep := "".pushn '━' 12 ++ "╋" ++ "".pushn '━' 13 ++ "╋" ++ "".pushn '━' 12
  let lines := (List.finRange 9).flatMap fun r =>
    (if r.val = 0 then [] else if r.val % 3 = 0 then [sep] else [gap]) ++ cellRow r
  -- No trailing spaces, so the board can be pasted into a `#guard_msgs` test.
  "\n".intercalate <| lines.map fun l => String.ofList (l.toList.reverse.dropWhile (· == ' ')).reverse

end Sudoku
