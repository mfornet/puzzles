module
public import Puzzles.Basic

/-!
# Exact cover

A puzzle whose rules are visible as data: items are switched on or off, and every
constraint covers some items and allows exactly one of them on (`exact`), or at most one.

Most "place things without conflicts" puzzles have this shape (sudoku, latin squares,
N-queens, tilings). Writing a puzzle this way makes two general solving steps available:

* `eliminate`: an item that is on switches off every other item of its constraints;
* `single`: the last candidate of an exact constraint is on (naked and hidden singles).

A puzzle with its own rules is connected to its exact-cover form by a
`Puzzle.Embedding P X.toPuzzle`, after which `encode` moves challenge proofs here.
-/

@[expose] public section

/-- An exact-cover problem. -/
structure ExactCover where
  Item : Type
  Constraint : Type
  [itemFintype : Fintype Item]
  [itemDecEq : DecidableEq Item]
  [conFintype : Fintype Constraint]
  /-- The items a constraint is about. -/
  covers : Constraint → Item → Bool
  /-- `true`: exactly one covered item is on. `false`: at most one. -/
  exact : Constraint → Bool

namespace ExactCover

variable (X : ExactCover)

instance : Fintype X.Item := X.itemFintype
instance : DecidableEq X.Item := X.itemDecEq
instance : Fintype X.Constraint := X.conFintype

/-- `g` respects constraint `con`. -/
def Satisfies (g : X.Item → Bool) (con : X.Constraint) : Prop :=
  (X.exact con = true → ∃ i, X.covers con i = true ∧ g i = true) ∧
  ∀ i j, X.covers con i = true → X.covers con j = true → g i = true → g j = true → i = j

instance (g : X.Item → Bool) (con : X.Constraint) : Decidable (X.Satisfies g con) := by
  unfold Satisfies; infer_instance

/-- The exact-cover problem as a puzzle: switch every item on or off. -/
abbrev toPuzzle : Puzzle where
  Domain := X.Item
  Image := Bool
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Unit
  inst := ()
  is_valid g := ∀ con, X.Satisfies g con
  is_valid_decidable _ := inferInstance

variable {X} {g : X.Item → Bool}

/-- An item that is on switches off every other item of each constraint it is in. -/
theorem eliminate (hg : X.toPuzzle.is_valid g) (con : X.Constraint) {i j : X.Item}
    (hi : X.covers con i = true) (hj : X.covers con j = true) (hne : i ≠ j) (hon : g i = true) :
    g j = false := by
  by_contra h
  exact hne ((hg con).2 i j hi hj hon (by simpa using h))

/-- The last candidate of an exact constraint is on. -/
theorem single (hg : X.toPuzzle.is_valid g) (con : X.Constraint) {i : X.Item}
    (hex : X.exact con = true)
    (hoff : ∀ j, X.covers con j = true → j ≠ i → g j = false) : g i = true := by
  obtain ⟨j, hj, hon⟩ := (hg con).1 hex
  by_cases hji : j = i
  · exact hji ▸ hon
  · simp [hoff j hj hji] at hon

end ExactCover
