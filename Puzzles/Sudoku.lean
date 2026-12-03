module
public import Puzzles.Basic
public import Puzzles.Challenge
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Sudoku

/-- A cell position `(row, column)`. -/
abbrev Cell := Fin 9 × Fin 9

/-- A digit `1..9`, stored as `0..8`. -/
abbrev Digit := Fin 9

/-- The givens of a sudoku: some cells are pre-filled. -/
abbrev Clues := Cell → Option Digit

/-- Two distinct cells constrain each other when they share a row, a column, or a 3×3 box. -/
def Peers (a b : Cell) : Prop :=
  a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2 ∨ (a.1.val / 3 = b.1.val / 3 ∧ a.2.val / 3 = b.2.val / 3))

instance : DecidableRel Peers := fun _ _ => by unfold Peers; infer_instance

/-- A full grid is valid if it agrees with the clues and no two peers share a digit. -/
def Valid (c : Clues) (s : Cell → Digit) : Prop :=
  (∀ k v, c k = some v → s k = v) ∧ (∀ a b, Peers a b → s a ≠ s b)

instance (c : Clues) : DecidablePred (Valid c) := fun _ => by unfold Valid; infer_instance

/-- The sudoku puzzle with the given clues. -/
abbrev puzzle (c : Clues) : Puzzle where
  Domain := Cell
  Image := Digit
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Clues
  inst := c
  is_valid := Valid c
  is_valid_decidable := inferInstance

/-- A partially filled grid for the sudoku with clues `c`. -/
structure Grid (c : Clues) where
  cells : Cell → Option Digit

instance (c : Clues) : Board (Grid c) (puzzle c) where
  get? b k := b.cells k
  empty := ⟨fun _ => none⟩
  update b k _ v := ⟨fun k' => if k' = k then some v else b.cells k'⟩
  empty_is_empty _ := rfl
  get?_update_self _ _ _ _ := by simp
  get?_update_ne _ _ _ _ _ h := by simp [Ne.symm h]
  ext b b' h := by cases b; cases b'; congr; funext k; exact h k

/-- All cells in row-major order. -/
def allCells : List Cell :=
  (List.finRange 9).flatMap fun r => (List.finRange 9).map fun col => (r, col)

theorem mem_allCells (k : Cell) : k ∈ allCells := by simp [allCells]

/-- Copy the clues of the cells in `l` into the board: every empty cell with a clue gets
its clue, everything else is left untouched. -/
def fillClues (c : Clues) : (l : List Cell) → (b : Grid c) → Board.Refined b
  | [], b => .rfl b
  | k :: l, b =>
    match hc : c k, hb : b.cells k with
    | some v, none =>
      (Board.Refined.forced b k (by simp [Board.get?, hb]) v
        fun _ (hf : Valid c _) _ => hf.1 k v hc).bind (fillClues c l)
    | _, _ => fillClues c l b

/-- Fill cells in row-major order: pick the first empty one. -/
def strategy (c : Clues) : Board.Strategy (Grid c) (puzzle c) where
  unassigned b := allCells.find? fun k => (b.cells k).isNone
  unassigned_find_some b := by
    rw [Option.isNone_iff_eq_none, List.find?_eq_none]
    constructor
    · intro h k
      have := h k (mem_allCells k)
      cases hk : b.cells k <;> simp_all [Board.get?]
    · intro h k _
      have := h k
      cases hk : b.cells k <;> simp_all [Board.get?]
  unassigned_spec b k h := by simpa [Board.get?] using List.find?_some h
  refine := fillClues c allCells

/-- Parse a grid from 81 characters: `1`-`9` are clues, anything else (`.`, `0`) is empty. -/
def Clues.ofString (s : String) : Clues := fun (r, col) =>
  match s.toList[r.val * 9 + col.val]? with
  | some ch =>
    if '1' ≤ ch ∧ ch ≤ '9' then some (Fin.ofNat 9 (ch.toNat - '1'.toNat)) else none
  | none => none

/-- Render a full grid as 9 lines of digits. -/
def render (s : Cell → Digit) : String :=
  "\n".intercalate <| (List.finRange 9).map fun r =>
    String.ofList <| (List.finRange 9).map fun col => Char.ofNat ('1'.toNat + (s (r, col)).val)

/-- Describe an outcome for the sudoku with clues `c`. -/
def describe {c : Clues} {b : Grid c} : Outcome (Board.SubSolutions b) → String
  | .solution u => "unique solution:\n" ++ render (Board.total u.default.1 (by
      obtain ⟨_, ⟨f, _, hf⟩, _⟩ := u.default
      exact fun k => by simp [hf k]))
  | .no_solution _ => "no solution"
  | .multiple _ => "multiple solutions"

/-- Render a partial grid as 9 lines, with `.` for empty cells. -/
def renderPartial {c : Clues} (b : Grid c) : String :=
  "\n".intercalate <| (List.finRange 9).map fun r =>
    String.ofList <| (List.finRange 9).map fun col =>
      match b.cells (r, col) with
      | some d => Char.ofNat ('1'.toNat + d.val)
      | none => '.'

/-- Solve the sudoku with the given clues by brute force and describe the result. -/
def solveString (s : String) : String :=
  let c := Clues.ofString s
  describe (Board.search (strategy c) Board.empty)

/-- Run only the heuristic on the empty board: print the outcome if it is already
determined, otherwise the refined board (which has the same solutions). -/
def refineString (s : String) : String :=
  let c := Clues.ofString s
  match Board.refineStep (strategy c) Board.empty with
  | .outcome o => describe o
  | .board b' _ _ => "refined board:\n" ++ renderPartial b'

/-! ### Writing answers to challenges -/

/-- A full grid from 81 characters `1`-`9` in row-major order, for writing answers.
Any other character reads as `1`. Listed as a literal builder in `#check_answer`. -/
def grid (s : String) : Cell → Digit := fun k => (Clues.ofString s k).getD 0

instance (c : Clues) : Render (puzzle c) := ⟨render⟩

/-- When every cell has a clue, the grid of clues is the only candidate: it is the unique
solution as soon as no two peers clash. Both hypotheses close with `decide +kernel`. -/
theorem solvedBy_of_complete {c : Clues} {s : Cell → Digit}
    (hc : ∀ k, c k = some (s k)) (hp : ∀ a b, Peers a b → s a ≠ s b) :
    (puzzle c).SolvedBy s :=
  ⟨⟨fun k v h => by rw [hc k] at h; exact Option.some.inj h, hp⟩,
    fun _ hg => funext fun k => hg.1 k _ (hc k)⟩

/-- Two peers with the same clue: no solution. -/
theorem no_solution_of_clash {c : Clues} {a b : Cell} (hp : Peers a b) {v : Digit}
    (ha : c a = some v) (hb : c b = some v) : ∀ f, ¬ (puzzle c).is_valid f :=
  fun _ hf => hf.2 a b hp ((hf.1 a v ha).trans (hf.1 b v hb).symm)

end Sudoku
