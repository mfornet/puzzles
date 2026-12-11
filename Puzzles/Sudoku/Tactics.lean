import Lean
import Puzzles.Lookahead.Tactic
import Puzzles.Sudoku.Solving

/-!
# Tactics for step-by-step sudoku answers

    def answer : Challenge := by
      sudoku_start
      lookahead! a1 -> 5
      …
      sudoku_finish

`sudoku_start` leaves the grid of the claim open and places every clue: the clue on, the
other digits of its cell off, and its digit off in the other cells of its row, column and box.
`sudoku_finish` reads the grid from the marks as a `Sudoku.grid "…"` literal. So the answer
has the shape `#check_answer` requires, and a `def` that does not reach `sudoku_finish` does
not compile. `sudoku_start_none` starts a proof that there is no solution instead: the goal is
a contradiction from the clues.

In between, the game-independent tactics of `Puzzles.Lookahead.Tactic` work: `lookahead`,
`lookahead_off`, `lookahead!`, `lookahead_off!`, `contra` and `propagate`. Cells are named as
the board panel labels them: column letter `a`–`i` (left to right), then row `1`–`9` (top to
bottom). `b3 -> 4` is the digit 4 in column b, row 3. `lookahead b3 -> 4` places it after a
contradiction from ruling it out; `lookahead_off b3 -> 4` rules it out after a contradiction
from placing it. As a term counted from 0, the same item is `((2, 1), 3)`.

The `sudoku_`-prefixed names (`sudoku_lookahead`, `sudoku_contra`, `sudoku_propagate`, …) are
kept as aliases.

`contra` finds a digit placed twice in a cell, row, column or box (placing marks the clash),
a cell with no digit left, or a digit with no place left in a row, column or box.

## Speed

Starting, placing and ruling out compute the new bitmasks in compiled code, with a few
operations on numbers that the kernel checks natively: a lookahead costs milliseconds, however
long the solve. The clues are read from their string once, as a number
(`Sudoku.Clues.ofString_list`), and the goal keeps them as `Sudoku.Clues.ofNat n` from then on.
`sudoku_finish` reads the final grid as a number too, and checks it on bitmasks: its items are
the bits marked on, every other bit is off, and no item rules out another (one number operation
per cell).
-/

open Lean Elab Tactic Meta Lookahead.Tactic

namespace Sudoku.Tactic

/-- The item with bit `b`. -/
def itemOfBit (b : Nat) : Cell × Digit :=
  ((Fin.ofNat 9 (b / 81), Fin.ofNat 9 (b / 9 % 9)), Fin.ofNat 9 (b % 9))

/-- The item `((r, x), d)` (counted from 0) as a term. -/
def itemTerm (r x d : Nat) : MetaM Term :=
  `(((($(quote r), $(quote x)), $(quote d)) : Sudoku.Cell × Sudoku.Digit))

/-- A contradiction found in the marks; cells as row and column, digits `0..8`. -/
inductive Rule where
  | noDigit (r x : Nat)
  | rowMissing (r d : Nat)
  | colMissing (x d : Nat)
  | boxMissing (b d : Nat)
  | peersClash (r₁ x₁ r₂ x₂ d : Nat)

/-- Look for a contradiction in the marks `on`, `off`. -/
def findRule (on off : Nat) : Option Rule :=
  let N := List.range 9
  let isOff (r x d : Nat) := off.testBit ((r * 9 + x) * 9 + d)
  let isOn (r x d : Nat) := on.testBit ((r * 9 + x) * 9 + d)
  let first {α} (l : List (Option α)) : Option α := (l.filterMap id).head?
  let peers (r₁ x₁ r₂ x₂ : Nat) :=
    (r₁, x₁) != (r₂, x₂) && (r₁ == r₂ || x₁ == x₂ || (r₁ / 3 == r₂ / 3 && x₁ / 3 == x₂ / 3))
  let cells := (List.range 81).map fun k => (k / 9, k % 9)
  first (cells.map fun (r, x) => if N.all (isOff r x) then some (.noDigit r x) else none)
  <|> first (N.flatMap fun r => N.map fun d =>
        if N.all (isOff r · d) then some (.rowMissing r d) else none)
  <|> first (N.flatMap fun x => N.map fun d =>
        if N.all (isOff · x d) then some (.colMissing x d) else none)
  <|> first (N.flatMap fun b => N.map fun d =>
        if N.all (fun i => isOff (b / 3 * 3 + i / 3) (b % 3 * 3 + i % 3) d)
        then some (.boxMissing b d) else none)
  <|> first (N.flatMap fun d => cells.flatMap fun (r₁, x₁) => cells.map fun (r₂, x₂) =>
        if peers r₁ x₁ r₂ x₂ && isOn r₁ x₁ d && isOn r₂ x₂ d
        then some (.peersClash r₁ x₁ r₂ x₂ d) else none)

/-- The proof of a contradiction rule, with `?_` for its checks. -/
def Rule.proof : Rule → MetaM Term
  | .noDigit r x => `(Sudoku.Contra.no_digit ($(num r), $(num x)) ?_)
  | .rowMissing r d => `(Sudoku.Contra.row_missing $(num r) $(num d) ?_)
  | .colMissing x d => `(Sudoku.Contra.col_missing $(num x) $(num d) ?_)
  | .boxMissing b d => `(Sudoku.Contra.box_missing $(num b) $(num d) ?_)
  | .peersClash r₁ x₁ r₂ x₂ d =>
    `(Sudoku.Contra.peers_clash ($(num r₁), $(num x₁)) ($(num r₂), $(num x₂)) $(num d) ?_ ?_ ?_)

/-- Sudoku for the lookahead tactics. -/
def game : Game where
  rules := ``Sudoku.rules
  name := "sudoku"
  parseItem _ c d := do
    let (r, x) ← parseCell c 9 9
    unless 1 ≤ d.getNat && d.getNat ≤ 9 do throwErrorAt d "expected a digit 1–9"
    return (← itemTerm r x (d.getNat - 1), (r * 9 + x) * 9 + (d.getNat - 1), true)
  masks _ := pure fun b v =>
    if v then (0, Sudoku.relatedMask (itemOfBit b) ^^^ 2 ^ b) else (0, 0)
  itemTerm _ b := itemTerm (b / 81) (b / 9 % 9) (b % 9)
  findContra _ on off := do
    let some rule := findRule on off | return none
    return some (← rule.proof)
  board _ on off := pure (Sudoku.Marks.ofBits on off).board

end Sudoku.Tactic

register_lookahead_game Sudoku.Tactic.game

namespace Sudoku.Tactic

/-- The string `s` of clues `c` defined as `Clues.ofString s` (possibly behind definitions,
like a challenge's `clues`). -/
partial def clueString (c : Expr) : MetaM String := do
  let c ← instantiateMVars c
  if c.isAppOfArity ``Sudoku.Clues.ofString 1 then
    if let .lit (.strVal s) := c.appArg! then return s
  let some c' ← unfoldDefinition? c
    | throwError "the clues are not given as `Sudoku.Clues.ofString \"…\"`: {c}"
  clueString c'

/-- `s` as a list literal of characters, `['5', '3', …]`, built directly as an expression
(elaborating the list syntax costs several milliseconds). -/
def charListTerm (s : String) : TermElabM Term :=
  Term.exprToSyntax (toExpr s.toList)

/-- A proof of `c = Clues.ofNat n` for clues given as a string (`Clues.ofString_list`). -/
def cluesEqTerm (c : Expr) : TermElabM Term := do
  let s ← clueString c
  let n := Syntax.mkNumLit (toString (Sudoku.Clues.listNat s.toList))
  `(Sudoku.Clues.ofString_list _ $(← charListTerm s) $n rfl (by decide +kernel))

end Sudoku.Tactic

/-- Turn the goal `Answer (Sudoku.puzzle c)` into `Lookahead.Solving (Sudoku.rules c) on off …`
with the clues placed, leaving the grid of the claim to `sudoku_finish`. -/
elab "sudoku_start" : tactic => do
  let c := (← whnfR (← getMainTarget)).appArg!.appArg!
  let hc ← Sudoku.Tactic.cluesEqTerm c
  evalTactic (← `(tactic| refine ⟨.unique ?sol, Sudoku.start _ ?_ ?_ $hc ?_ ?_ ?_⟩))
  -- `?sol` is filled in by `sudoku_finish`; hide it from the goal list.
  setGoals (← (← getGoals).filterM fun g => return (← g.getTag).eraseMacroScopes != `sol)
  solveNumberGoals
  (← getMainGoal).setTag .anonymous

/-- Start a proof that there is no solution: the goal is a contradiction from the clues. -/
elab "sudoku_start_none" : tactic => do
  let c := (← whnfR (← getMainTarget)).appArg!.appArg!
  let hc ← Sudoku.Tactic.cluesEqTerm c
  evalTactic (← `(tactic| refine ⟨.none, Sudoku.start_none _ ?_ ?_ $hc ?_ ?_ ?_⟩))
  solveNumberGoals
  (← getMainGoal).setTag .anonymous

/-- Close the solving goal when every cell has a digit marked on: fill in the grid of the
claim with the marked grid and check it with `decide +kernel`. -/
elab "sudoku_finish" : tactic => do
  let some goal ← Sudoku.Tactic.game.goal? (← getMainTarget)
    | throwError "sudoku_finish: not a sudoku goal"
  unless goal.solving do throwError "sudoku_finish: this is a contradiction goal"
  unless (goal.rules.getArg! 0).isAppOfArity ``Sudoku.Clues.ofNat 1 do
    throwError "sudoku_finish: the clues are not a number yet; start with `sudoku_start`"
  let s := (Sudoku.Marks.ofBits goal.on goal.off).render
  if s.contains '.' then
    throwError "sudoku_finish: the board is not complete yet:\n{s}"
  let chars ← Sudoku.Tactic.charListTerm s
  let n := Syntax.mkNumLit (toString (Sudoku.Clues.listNat s.toList))
  evalTactic (← `(tactic| refine Sudoku.finish_fast $(Syntax.mkStrLit s) $chars rfl $n _
    (by decide +kernel) ?_ ?_ ?_ ?_))
  solveNumberGoals
  evalTactic (← `(tactic| all_goals decide +kernel))

/-! ### The former names -/

/-- `lookahead`, for sudoku. -/
macro (priority := high) "sudoku_lookahead " i:lookaheadItem : tactic =>
  `(tactic| lookahead $i:lookaheadItem)
macro "sudoku_lookahead " i:term : tactic => `(tactic| lookahead $i:term)
/-- `lookahead_off`, for sudoku. -/
macro (priority := high) "sudoku_lookahead_off " i:lookaheadItem : tactic =>
  `(tactic| lookahead_off $i:lookaheadItem)
macro "sudoku_lookahead_off " i:term : tactic => `(tactic| lookahead_off $i:term)
/-- `lookahead!`, for sudoku. -/
macro (priority := high) "sudoku_lookahead! " i:lookaheadItem : tactic =>
  `(tactic| lookahead! $i:lookaheadItem)
macro "sudoku_lookahead! " i:term : tactic => `(tactic| lookahead! $i:term)
/-- `lookahead_off!`, for sudoku. -/
macro (priority := high) "sudoku_lookahead_off! " i:lookaheadItem : tactic =>
  `(tactic| lookahead_off! $i:lookaheadItem)
macro "sudoku_lookahead_off! " i:term : tactic => `(tactic| lookahead_off! $i:term)
/-- `contra`, for sudoku. -/
macro "sudoku_contra" : tactic => `(tactic| contra)
/-- `propagate`, for sudoku: place again every digit marked on. -/
macro "sudoku_propagate" : tactic => `(tactic| propagate)
/-- The cells step, done as `propagate` (which also marks off peers). -/
macro "sudoku_cells" : tactic => `(tactic| propagate)
/-- The peers step, done as `propagate` (which also marks off the cell's other digits). -/
macro "peer_elimination" : tactic => `(tactic| propagate)
