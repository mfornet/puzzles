import Challenges

/-!
Challenges proved by moving to another encoding with `encode`. Run

    lake env lean Tests/Encodings.lean
-/

open Sudoku

/-! ### Generic one-hot form -/

namespace Tests.Encodings.OneHotS002
open Challenges.Sudoku.S002

def answer : Challenge where
  claim := .none
  holds := by
    encode (puzzle clues).toOneHot
    -- ⊢ ∀ g, ¬ (puzzle clues).oneHot.is_valid g
    rintro g ⟨_, hv⟩
    exact no_solution_of_clash (a := (8, 7)) (b := (8, 8)) (v := 6)
      (by decide) (by decide +kernel) (by decide +kernel) _ hv

/--
info: Tests.Encodings.OneHotS002.answer: accepted
no solution
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.Encodings.OneHotS002

/-! ### Exact cover -/

namespace Tests.Encodings.CoverS002
open Challenges.Sudoku.S002

-- Row 8 would need `7` (stored as `6`) in both columns 7 and 8.
def answer : Challenge where
  claim := .none
  holds := by
    encode toExactCover clues
    intro g (hg : (cover clues).toPuzzle.is_valid g)
    have h₇ := clue_on hg (k := (8, 7)) (d := 6) (by decide +kernel)
    have h₈ := clue_on hg (k := (8, 8)) (d := 6) (by decide +kernel)
    -- Both are in the constraint "row 8 holds 7 once": the first switches the second off.
    have := ExactCover.eliminate hg (.row 8 6) (j := ((8, 8), 6))
      (by decide) (by decide) (by decide) h₇
    simp [h₈] at this

/--
info: Tests.Encodings.CoverS002.answer: accepted
no solution
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.Encodings.CoverS002

namespace Tests.Encodings.CoverS004
open Challenges.Sudoku.S004

-- The only empty cell is (0, 0). Row 0 is missing `5` (stored as `4`), so it goes there.
def answer : Challenge where
  claim := .unique
    (grid "534678912672195348198342567859761423426853791713924856961537284287419635345286179")
  holds := by
    encode toExactCover clues
    refine ⟨satisfies_of_valid ⟨by decide +kernel, by decide +kernel⟩,
      fun g (hg : (cover clues).toPuzzle.is_valid g) => ?_⟩
    apply eq_oneHotGrid hg
    intro k
    by_cases hk : k = (0, 0)
    · subst hk
      show g ((0, 0), 4) = true
      -- Hidden single: in "row 0 holds 5 once", every other candidate is a clued cell.
      have hrow : ∀ col : Fin 9, col ≠ 0 → ∃ d, d ≠ 4 ∧ clues (0, col) = some d := by
        decide +kernel
      refine ExactCover.single hg (.row 0 4) rfl fun ⟨⟨r, col⟩, d⟩ hj hne => ?_
      simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨d, hd, hc⟩ := hrow col (by rintro rfl; exact hne rfl)
      exact off_of_clue hg hc hd
    · exact clue_on hg (by revert k; decide +kernel)

/--
info: Tests.Encodings.CoverS004.answer: accepted
unique solution:
534678912
672195348
198342567
859761423
426853791
713924856
961537284
287419635
345286179
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.Encodings.CoverS004
