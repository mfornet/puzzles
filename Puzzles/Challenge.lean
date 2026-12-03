module
public import Puzzles.Basic

/-!
# Challenges

A challenge asks the player for an `Answer P`: an explicit claim about the puzzle `P`
(the data, which the checker displays) together with a proof that the claim holds.

A challenge file fixes the statement as a named type, e.g.

    abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

and the player submits `def answer : Challenge := { claim := …, holds := … }`.
`#check_answer` (in `Puzzles.Check`) validates a submission.
-/

@[expose] public section

namespace Puzzle

/-- `f` is the one and only solution of `P`. -/
def SolvedBy (P : Puzzle) (f : P.Domain → P.Image) : Prop :=
  P.is_valid f ∧ ∀ g, P.is_valid g → g = f

end Puzzle

/-- What the player says about the puzzle. Every case carries its evidence as data,
so a claim can be shown to people, not only proved. -/
inductive Claim (P : Puzzle) where
  /-- `f` is the only solution. -/
  | unique (f : P.Domain → P.Image)
  /-- There is no solution. -/
  | none
  /-- `f` and `g` are two different solutions. -/
  | multiple (f g : P.Domain → P.Image)

namespace Claim

/-- What must be proved for a claim to be accepted. -/
def Holds {P : Puzzle} : Claim P → Prop
  | .unique f => P.SolvedBy f
  | .none => ∀ f, ¬ P.is_valid f
  | .multiple f g => f ≠ g ∧ P.is_valid f ∧ P.is_valid g

end Claim

/-- A claim about `P` together with a proof that it holds. -/
structure Answer (P : Puzzle) where
  claim : Claim P
  holds : claim.Holds

/-- How to show a full assignment of `P` to people. -/
class Render (P : Puzzle) where
  render : (P.Domain → P.Image) → String

namespace Claim

/-- Describe a claim in words, rendering the assignments it carries. -/
def describe {P : Puzzle} [Render P] : Claim P → String
  | .unique f => "unique solution:\n" ++ Render.render f
  | .none => "no solution"
  | .multiple f g =>
    "multiple solutions, for example:\n" ++ Render.render f ++ "\nand\n" ++ Render.render g

end Claim
