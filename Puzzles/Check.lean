import Lean
import Puzzles.Challenge

/-!
# Checking answers to challenges

    #check_answer answer : Challenge using Sudoku.grid

accepts `answer` when

1. its type is (definitionally) the challenge type `Challenge`;
2. it depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
   (this rejects `sorry` and `native_decide`);
3. its value is written as `{ claim := …, holds := … }` where every assignment in the claim
   is a literal: one of the builders listed after `using` applied to literals only (strings,
   or natural number numerals such as the size of a board).
   This keeps the answer explicit: the claim cannot be computed by a solver.

It then shows the claim. The claim is evaluated from the checked expression, not from
the compiled `answer`, so `@[implemented_by]` cannot make it show something else.
-/

open Lean Elab Command Meta

namespace Puzzles.Check

def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- A literal: a raw literal, or a natural number numeral `(n : Nat)` (such as the size of a
board, an implicit argument of some builders). -/
def isLiteral (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isLit || (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat &&
    (e.getArg! 1).isRawNatLit &&
    (e.getArg! 2).isAppOfArity ``instOfNatNat 1 && (e.getArg! 2).appArg! == e.getArg! 1)

/-- `e` must be one of `builders` applied to literals only. -/
def checkLiteral (builders : Array Name) (e : Expr) : MetaM Unit := do
  let e := e.consumeMData
  let isBuilder := match e.getAppFn with
    | .const n _ => builders.contains n
    | _ => false
  unless isBuilder && e.getAppArgs.all isLiteral do
    throwError "every assignment in the claim must be a literal: one of {builders.toList} \
      applied to literals only, but got{indentExpr e}"

/-- The claim must be a `Claim` constructor whose assignments are literals. -/
def checkClaim (builders : Array Name) (claim : Expr) : MetaM Unit := do
  let claim := claim.consumeMData
  match claim.getAppFn, claim.getAppArgs with
  | .const ``Claim.unique _, #[_, f] => checkLiteral builders f
  | .const ``Claim.none _, #[_] => pure ()
  | .const ``Claim.multiple _, #[_, f, g] =>
    checkLiteral builders f
    checkLiteral builders g
  | _, _ => throwError "the claim must be written with a `Claim` constructor, but got{indentExpr claim}"

unsafe def evalStringUnsafe (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

@[implemented_by evalStringUnsafe]
opaque evalString (e : Expr) : MetaM String

syntax (name := checkAnswer) "#check_answer " ident " : " ident (" using " ident,+)? : command

elab_rules : command
  | `(#check_answer $ans:ident : $chal:ident $[using $bs,*]?) => liftTermElabM do
    let ansName ← realizeGlobalConstNoOverloadWithInfo ans
    let chalName ← realizeGlobalConstNoOverloadWithInfo chal
    let builders ← (bs.map (·.getElems) |>.getD #[]).mapM fun b => realizeGlobalConstNoOverloadWithInfo b
    let some (.defnInfo info) := (← getEnv).find? ansName
      | throwError "`{ansName}` must be a `def`"
    unless info.levelParams.isEmpty do
      throwError "`{ansName}` must not be universe polymorphic"
    -- Reducible transparency: unfolds `abbrev Challenge := Answer …` but not the puzzle data,
    -- so a mismatch fails fast instead of comparing two puzzles cell by cell.
    unless ← withReducible <| isDefEq info.type (mkConst chalName) do
      throwError "`{ansName}` has type{indentExpr info.type}\nbut the challenge is{indentExpr (mkConst chalName)}"
    let bad := (← collectAxioms ansName).filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do
      throwError "`{ansName}` depends on axioms that are not allowed: {bad.toList}"
    let value := info.value.consumeMData
    let claim ← match value.getAppFn, value.getAppArgs with
      | .const ``Answer.mk _, #[_, claim, _] => pure claim
      | _, _ => throwError "`{ansName}` must be written as `\{ claim := …, holds := … }`, but its value is{indentExpr value}"
    checkClaim builders claim
    let desc ← evalString (← mkAppM ``Claim.describe #[claim])
    logInfo m!"{ansName}: accepted\n{desc}"

end Puzzles.Check
