module
public import Puzzles.Sudoku.Basic
public import Puzzles.ExactCover
public import Puzzles.Embedding
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Sudoku as exact cover

Items are `(cell, digit)` pairs, on when the cell holds the digit. Constraints: every cell
holds exactly one digit, every digit appears exactly once in every row, column and box,
and every clue is on.

`toExactCover c` embeds `puzzle c` into `(cover c).toPuzzle`, so `encode toExactCover c`
moves a challenge proof here, where `ExactCover.single` and `ExactCover.eliminate` apply.
-/

@[expose] public section

namespace Sudoku

/-! ### Boxes -/

/-- The box of a cell, numbered `0..8` in row-major order. -/
def boxOf (a : Cell) : Fin 9 :=
  ⟨a.1.val / 3 * 3 + a.2.val / 3, by have := a.1.isLt; have := a.2.isLt; omega⟩

/-- The cell at position `i` of box `b`, both numbered `0..8` in row-major order. -/
def boxCell (b i : Fin 9) : Cell :=
  (⟨b.val / 3 * 3 + i.val / 3, by have := b.isLt; have := i.isLt; omega⟩,
   ⟨b.val % 3 * 3 + i.val % 3, by omega⟩)

theorem boxOf_boxCell : ∀ b i, boxOf (boxCell b i) = b := by decide

theorem peers_boxCell : ∀ b i j, i ≠ j → Peers (boxCell b i) (boxCell b j) := by decide +kernel

theorem boxOf_eq {a b : Cell} (h₁ : a.1.val / 3 = b.1.val / 3) (h₂ : a.2.val / 3 = b.2.val / 3) :
    boxOf a = boxOf b :=
  Fin.ext (by simp [boxOf, h₁, h₂])

theorem sameBox_of_boxOf_eq {a b : Cell} (h : boxOf a = boxOf b) :
    a.1.val / 3 = b.1.val / 3 ∧ a.2.val / 3 = b.2.val / 3 := by
  have := a.2.isLt; have := b.2.isLt
  simp only [boxOf, Fin.mk.injEq] at h
  omega

/-! ### The exact-cover problem -/

/-- The constraints of a sudoku. -/
inductive Con where
  | cell (k : Cell)
  | row (r : Fin 9) (d : Digit)
  | col (col : Fin 9) (d : Digit)
  | box (b : Fin 9) (d : Digit)
  | clue (k : Cell)
  deriving Fintype

/-- The items each constraint is about. -/
def Con.covers (c : Clues) : Con → Cell × Digit → Bool
  | .cell k, i => i.1 == k
  | .row r d, i => i.1.1 == r && i.2 == d
  | .col x d, i => i.1.2 == x && i.2 == d
  | .box b d, i => boxOf i.1 == b && i.2 == d
  | .clue k, i => i.1 == k && c k == some i.2

/-- All constraints need exactly one item on, except the clue of an empty cell, which
covers nothing. -/
def Con.exact (c : Clues) : Con → Bool
  | .clue k => (c k).isSome
  | _ => true

/-- Sudoku with clues `c`, as exact cover. -/
abbrev cover (c : Clues) : ExactCover where
  Item := Cell × Digit
  Constraint := Con
  covers := Con.covers c
  exact := Con.exact c

/-! ### The embedding -/

/-- A grid in one-hot form. -/
abbrev oneHotGrid (f : Cell → Digit) (i : Cell × Digit) : Bool := f i.1 = i.2

section
variable {c : Clues} {f : Cell → Digit}

theorem satisfies_of_valid (hv : Valid c f) : (cover c).toPuzzle.is_valid (oneHotGrid f) := by
  -- Two cells in the same row, column or box with the same digit are the same cell.
  have uniq : ∀ a b : Cell, f a = f b →
      (a.1 = b.1 ∨ a.2 = b.2 ∨ (a.1.val / 3 = b.1.val / 3 ∧ a.2.val / 3 = b.2.val / 3)) →
      a = b :=
    fun a b h hu => by_contra fun hne => hv.2 a b ⟨hne, hu⟩ h
  -- Nine cells with different digits hold every digit.
  have onto : ∀ φ : Fin 9 → Cell, (∀ i j, f (φ i) = f (φ j) → i = j) →
      ∀ d, ∃ i, f (φ i) = d :=
    fun φ h => Finite.surjective_of_injective (f := f ∘ φ) fun i j hij => h i j hij
  intro con
  cases con with
  | cell k =>
    refine ⟨fun _ => ⟨(k, f k), by simp [Con.covers], by simp⟩, ?_⟩
    rintro ⟨k₁, d₁⟩ ⟨k₂, d₂⟩ h₁ h₂ g₁ g₂
    simp_all [Con.covers]
  | row r d =>
    refine ⟨fun _ => ?_, ?_⟩
    · obtain ⟨col, hcol⟩ := onto (fun col => (r, col))
        (fun x y h => (Prod.mk.inj (uniq _ _ h (.inl rfl))).2) d
      exact ⟨((r, col), d), by simp [Con.covers], by simpa using hcol⟩
    · rintro ⟨⟨r₁, c₁⟩, d₁⟩ ⟨⟨r₂, c₂⟩, d₂⟩ h₁ h₂ g₁ g₂
      simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl⟩ := h₂
      simp only [oneHotGrid, decide_eq_true_eq] at g₁ g₂
      rw [uniq _ _ (g₁.trans g₂.symm) (.inl rfl)]
  | col col d =>
    refine ⟨fun _ => ?_, ?_⟩
    · obtain ⟨r, hr⟩ := onto (fun r => (r, col))
        (fun x y h => (Prod.mk.inj (uniq _ _ h (.inr (.inl rfl)))).1) d
      exact ⟨((r, col), d), by simp [Con.covers], by simpa using hr⟩
    · rintro ⟨⟨r₁, c₁⟩, d₁⟩ ⟨⟨r₂, c₂⟩, d₂⟩ h₁ h₂ g₁ g₂
      simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl⟩ := h₂
      simp only [oneHotGrid, decide_eq_true_eq] at g₁ g₂
      rw [uniq _ _ (g₁.trans g₂.symm) (.inr (.inl rfl))]
  | box b d =>
    refine ⟨fun _ => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := onto (boxCell b) (fun i j h => by
        by_contra hne
        exact hv.2 _ _ (peers_boxCell b i j hne) h) d
      exact ⟨(boxCell b i, d), by simp [Con.covers, boxOf_boxCell], by simpa using hi⟩
    · rintro ⟨k₁, d₁⟩ ⟨k₂, d₂⟩ h₁ h₂ g₁ g₂
      simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      obtain ⟨hb₁, rfl⟩ := h₁
      obtain ⟨hb₂, rfl⟩ := h₂
      simp only [oneHotGrid, decide_eq_true_eq] at g₁ g₂
      rw [uniq _ _ (g₁.trans g₂.symm) (.inr (.inr (sameBox_of_boxOf_eq (hb₁.trans hb₂.symm))))]
  | clue k =>
    refine ⟨fun hex => ?_, ?_⟩
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hex
      exact ⟨(k, d), by simp [Con.covers, hd], by simpa using hv.1 k d hd⟩
    · rintro ⟨k₁, d₁⟩ ⟨k₂, d₂⟩ h₁ h₂ - -
      simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      obtain ⟨rfl, hd₁⟩ := h₁
      obtain ⟨rfl, hd₂⟩ := h₂
      rw [Option.some.inj (hd₁.symm.trans hd₂)]

theorem valid_of_satisfies (hg : (cover c).toPuzzle.is_valid (oneHotGrid f)) : Valid c f := by
  refine ⟨fun k d hc => ?_, fun a b ⟨hne, hu⟩ heq => hne ?_⟩
  · obtain ⟨⟨k', d'⟩, hcov, hon⟩ := (hg (.clue k)).1 (by simp [Con.exact, hc])
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hcov
    obtain ⟨rfl, hd'⟩ := hcov
    simpa [Option.some.inj (hc.symm.trans hd')] using hon
  · -- `a` and `b` share a constraint, and both hold `f a`.
    have key : ∀ con : Con, Con.covers c con (a, f a) = true → Con.covers c con (b, f a) = true →
        a = b :=
      fun con h₁ h₂ => congrArg Prod.fst ((hg con).2 _ _ h₁ h₂ (by simp) (by simp [heq]))
    rcases hu with hr | hc | ⟨h₁, h₂⟩
    · exact key (.row a.1 (f a)) (by simp [Con.covers]) (by simp [Con.covers, hr])
    · exact key (.col a.2 (f a)) (by simp [Con.covers]) (by simp [Con.covers, hc])
    · exact key (.box (boxOf a) (f a)) (by simp [Con.covers])
        (by simp [Con.covers, boxOf_eq h₁ h₂])

end

/-- Sudoku embeds into its exact-cover form. -/
def toExactCover (c : Clues) : Puzzle.Embedding (puzzle c) (cover c).toPuzzle where
  toFun := oneHotGrid
  inj f g h := funext fun k => by
    simpa [eq_comm] using congrFun h (k, f k)
  valid_iff _ := ⟨valid_of_satisfies, satisfies_of_valid⟩

@[encode_simps] theorem toExactCover_toFun (c : Clues) : (toExactCover c).toFun = oneHotGrid := rfl

/-! ### Shortcuts for sudoku

These are `ExactCover.single` and `ExactCover.eliminate` applied to the cell and clue
constraints. -/

section Steps
variable {c : Clues} {g : Cell × Digit → Bool}

/-- A clue is on. -/
theorem clue_on (hg : (cover c).toPuzzle.is_valid g) {k : Cell} {d : Digit}
    (hc : c k = some d) : g (k, d) = true :=
  ExactCover.single hg (.clue k) (by simp [Con.exact, hc]) fun j hj hne => by
    simp only [Con.covers, hc, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hj
    exact absurd (Prod.ext hj.1 hj.2.symm) hne

/-- A cell whose clue is `d'` does not hold any other digit. -/
theorem off_of_clue (hg : (cover c).toPuzzle.is_valid g) {k : Cell} {d d' : Digit}
    (hc : c k = some d') (hne : d' ≠ d) : g (k, d) = false :=
  ExactCover.eliminate hg (.cell k) (i := (k, d')) (by simp [Con.covers]) (by simp [Con.covers])
    (by simp [hne]) (clue_on hg hc)

/-- A valid grid is determined by one digit per cell. -/
theorem eq_oneHotGrid (hg : (cover c).toPuzzle.is_valid g) {f : Cell → Digit}
    (h : ∀ k, g (k, f k) = true) : g = oneHotGrid f := by
  funext ⟨k, d⟩
  by_cases hd : f k = d
  · subst hd
    simp [h k]
  · simpa [oneHotGrid, hd] using ExactCover.eliminate hg (.cell k) (i := (k, f k)) (j := (k, d))
      (by simp [Con.covers]) (by simp [Con.covers]) (by simp [hd]) (h k)

end Steps

end Sudoku
