import Lean
import Puzzles.Check
import Puzzles.Lookahead.Basic

/-!
# Tactics for solving by lookahead, for any game

The goals are `Lookahead.Solving R on off G` and `Lookahead.Contra R on off`
(`Puzzles.Lookahead.Basic`). These tactics work on them for every game:

* `lookahead b3 -> 4`: prove item `b3 -> 4`. First goal: a contradiction with it the other way.
  Second goal: the current goal with it set.
* `lookahead_off b3 -> 4`: prove it does not hold, the same way round.
* `lookahead! b3 -> 4`, `lookahead_off! b3 -> 4`: the same, closing the contradiction with
  `contra` right away.
* `contra`: close a contradiction goal with a rule the game knows, or an item marked both
  on and off.
* `propagate`: set again every marked item, which also sets what it forces.

How `b3 -> 4` reads is up to the game (for sudoku, digit 4 in column b, row 3; for binairo, a
black cell). Every tactic also takes the item as a term of the game's item type, set to `true`:
`lookahead ((2, 1), 3)`.

## Adding a game

A game fills in a `Game` (how to read items, what setting an item forces, its contradiction
rules, how to draw the board) and registers it with `register_lookahead_game myGame`. That
makes the tactics above work on its goals, and shows its goals as the board. Starting and
finishing are game-specific (`sudoku_start`, `binairo_finish`, …); `solveNumberGoals` helps.

Every step computes the new bitmasks in compiled code and passes them as literals, with
equations checked by `decide +kernel`: a step costs milliseconds.
-/

open Lean Elab Tactic Meta

namespace Lookahead.Tactic

/-- The number `k` of a literal `(k : α)` (`OfNat.ofNat`) or a raw literal. -/
def litNat? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else e.rawNatLit?

/-- The value of a closed natural number expression: read directly if it is a literal,
otherwise compiled and evaluated. -/
def evalNat (e : Expr) : MetaM Nat := do
  if let some n := litNat? e then return n
  let s ← Puzzles.Check.evalString (← mkAppM ``toString #[e])
  let some n := s.toNat? | throwError "evalNat: not a number: {s}"
  return n

/-- Run `k` with a recursion limit large enough to check equations on long literals (such as
a puzzle read from a string of a few hundred characters). -/
def withDeepRecursion {α} (k : TacticM α) : TacticM α :=
  withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 100000 }) k

/-- A numeral as a term. -/
def num (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- `true` or `false` as a term. -/
def boolTerm (b : Bool) : Term := mkIdent (if b then ``true else ``false)

/-- Close every goal `?n = e` with `?n` an unassigned number: evaluate `e` (compiled), set
`?n` to the result, and check the equation with `decide +kernel`. Drop the goals of the numbers
themselves. -/
def solveNumberGoals : TacticM Unit := do
  let goals ← getGoals
  -- Repeat: a number may only be computable once an earlier one is known.
  let mut progress := true
  while progress do
    progress := false
    for g in goals do
      if ← g.isAssigned then continue
      let ty ← instantiateMVars (← g.getType)
      let some (_, lhs, rhs) := ty.eq? | continue
      unless lhs.isMVar && !rhs.hasMVar do continue
      if ← lhs.mvarId!.isAssigned then continue
      lhs.mvarId!.assign (mkNatLit (← evalNat rhs))
      let gs ← Term.withSynthesize <| g.withContext do
        setGoals [g]
        evalTactic (← `(tactic| decide +kernel))
        getGoals
      unless gs.isEmpty do throwError "solveNumberGoals: goals left"
      progress := true
  setGoals (← goals.filterM fun g => return !(← g.isAssigned))

/-- A goal `Lookahead.Solving R on off G` (`solving`) or `Lookahead.Contra R on off`, with
the marks read as numbers. -/
structure Goal where
  solving : Bool
  rules : Expr
  on : Nat
  off : Nat

/-- Read a lookahead goal. `none` if `ty` is not one, or its marks cannot be evaluated. -/
def goal? (ty : Expr) : MetaM (Option Goal) := do
  let ty ← instantiateMVars ty
  let (solving, R, on, off) ← match ty.getAppFn.constName?, ty.getAppNumArgs with
    | some ``Lookahead.Solving, 5 => pure (true, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3)
    | some ``Lookahead.Contra, 4 => pure (false, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3)
    | _, _ => return none
  if R.hasFVar || R.hasMVar || on.hasFVar || on.hasMVar || off.hasFVar || off.hasMVar then
    return none
  return some ⟨solving, R, ← evalNat on, ← evalNat off⟩

/-- What the tactics need to know about a game. Its goals are those whose rules `R` are an
application of the constant `rules`. Item bits are those of `Rules.bit`. -/
structure Game where
  /-- The head constant of the game's `Rules`, e.g. `Sudoku.rules`. -/
  rules : Name
  /-- Shown in the goal, e.g. `sudoku`. -/
  name : String
  /-- Read an item written `c -> n` (`c` a cell like `b3`) for rules `R`: the item as a term,
  its bit, and its value (`lookahead` proves the item has it, `lookahead_off` that it does not). -/
  parseItem : (R : Expr) → (c : TSyntax `ident) → (n : TSyntax `num) → MetaM (Term × Nat × Bool)
  /-- `Rules.onMask` and `Rules.offMask` of the item with a given bit, for rules `R`, as
  compiled code. -/
  masks : (R : Expr) → MetaM (Nat → Bool → Nat × Nat) := fun _ => pure fun _ _ => (0, 0)
  /-- The item with a given bit, as a term. -/
  itemTerm : (R : Expr) → Nat → MetaM Term
  /-- A proof of `Lookahead.Contra R on off` from the game's own rules, with `?_` for
  hypotheses that close with `decide +kernel`. -/
  findContra : (R : Expr) → (on off : Nat) → MetaM (Option Term) := fun _ _ _ => pure none
  /-- The board as text, for the goal display. -/
  board : (R : Expr) → (on off : Nat) → MetaM String

namespace Game

/-- `g`'s goal, if `ty` is one. -/
def goal? (g : Game) (ty : Expr) : MetaM (Option Goal) := do
  let some goal ← Tactic.goal? ty | return none
  unless goal.rules.getAppFn.constName? == some g.rules do return none
  return goal

/-- The marks `(on, off)` after setting the item with bit `b` to `v`: `Rules.set`. -/
def set (masks : Nat → Bool → Nat × Nat) (b : Nat) (v : Bool) (on off : Nat) : Nat × Nat :=
  let (mOn, mOff) := masks b v
  (on ||| mOn ||| (if v then 2 ^ b else 0), off ||| mOff ||| (if v then 0 else 2 ^ b))

/-- Lookahead on item `i` (with bit `b`): prove it is `v`. -/
def lookahead (g : Game) (goal : Goal) (i : Term) (b : Nat) (v : Bool) : TacticM Unit := do
  let masks ← g.masks goal.rules
  let (on₁, off₁) := set masks b (!v) goal.on goal.off
  let (on₂, off₂) := set masks b v goal.on goal.off
  let thm := mkIdent <|
    if goal.solving then ``Lookahead.Solving.lookahead else ``Lookahead.Contra.lookahead
  evalTactic (← `(tactic| refine $thm $i $(boolTerm v) $(num on₁) $(num off₁) $(num on₂)
    $(num off₂) (by decide +kernel) (by decide +kernel) ?_ ?_))

/-- Close the contradiction goal. -/
def contra (g : Game) (goal : Goal) : TacticM Unit := do
  if goal.solving then throwError "contra: not a contradiction goal"
  let both := goal.on &&& goal.off
  let proof ← if both != 0 then
      let b := (List.range both.log2.succ).find? (both.testBit ·) |>.getD 0
      `(Lookahead.Contra.overlap $(← g.itemTerm goal.rules b) ?_ ?_)
    else match ← g.findContra goal.rules goal.on goal.off with
      | some proof => pure proof
      | none => throwError "contra: no contradiction found"
  evalTactic (← `(tactic| (refine $proof <;> decide +kernel)))

/-- Set again every marked item. -/
def propagate (goal : Goal) : TacticM Unit := do
  let thm := mkIdent <|
    if goal.solving then ``Lookahead.Solving.propagate else ``Lookahead.Contra.propagate
  evalTactic (← `(tactic| refine $thm ?_ ?_ ?_ ?_ ?_))
  solveNumberGoals

end Game

/-! ### The tactics -/

/-- An item as the board labels it, e.g. `b3 -> 4`; see the game. -/
syntax lookaheadItem := ident " -> " num

/-- `lookahead b3 -> 4` proves item `b3 -> 4`. First goal: a contradiction (`Lookahead.Contra`)
with it the other way. Second goal: the current goal with it set. Works inside a contradiction
goal too, so lookaheads nest. -/
syntax (name := lookaheadItemTac) (priority := high) "lookahead " lookaheadItem : tactic

/-- `lookahead i` with the item as a term `i` of the game's item type, set to `true`. -/
syntax (name := lookaheadTermTac) "lookahead " term : tactic

/-- `lookahead_off b3 -> 4` proves item `b3 -> 4` does not hold. First goal: a contradiction
with it set. Second goal: the current goal with it set the other way. -/
syntax (name := lookaheadOffItemTac) (priority := high) "lookahead_off " lookaheadItem : tactic

/-- `lookahead_off i` with the item as a term `i` of the game's item type, set to `false`. -/
syntax (name := lookaheadOffTermTac) "lookahead_off " term : tactic

/-- Close a contradiction goal: an item marked both on and off, or a rule of the game. -/
syntax (name := contraTac) "contra" : tactic

/-- Set again every marked item, which also sets the items it forces. -/
syntax (name := propagateTac) "propagate" : tactic

/-- `lookahead! b3 -> 4`: `lookahead b3 -> 4`, closing the contradiction with `contra`. -/
macro (priority := high) "lookahead! " i:lookaheadItem : tactic =>
  `(tactic| (lookahead $i:lookaheadItem; contra))

/-- `lookahead! i` with the item as a term. -/
macro "lookahead! " i:term : tactic => `(tactic| (lookahead $i:term; contra))

/-- `lookahead_off! b3 -> 4`: `lookahead_off b3 -> 4`, closing the contradiction with
`contra`. -/
macro (priority := high) "lookahead_off! " i:lookaheadItem : tactic =>
  `(tactic| (lookahead_off $i:lookaheadItem; contra))

/-- `lookahead_off! i` with the item as a term. -/
macro "lookahead_off! " i:term : tactic => `(tactic| (lookahead_off $i:term; contra))

namespace Game

/-- The bit of item term `t` for rules `R`, evaluated. -/
def termBit (R t : Expr) : MetaM Nat := do
  evalNat (← mkAppM ``Lookahead.Rules.bit #[R, t])

/-- Run one of the tactics above on a goal of `g`; `throwUnsupportedSyntax` on other goals,
so that another game can take it. -/
def run (g : Game) (stx : Syntax) : TacticM Unit := do
  let some goal ← g.goal? (← getMainTarget) | throwUnsupportedSyntax
  let byTerm (t : Term) (v : Bool) : TacticM Unit := do
    let ty ← inferType goal.rules
    let I := ty.appArg!
    let e ← Term.elabTermEnsuringType t I |>.run'
    g.lookahead goal t (← termBit goal.rules (← instantiateMVars e)) v
  match stx with
  | `(tactic| lookahead $c:ident -> $n:num) =>
    let (i, b, v) ← g.parseItem goal.rules c n
    g.lookahead goal i b v
  | `(tactic| lookahead_off $c:ident -> $n:num) =>
    let (i, b, v) ← g.parseItem goal.rules c n
    g.lookahead goal i b (!v)
  | `(tactic| lookahead $t:term) => byTerm t true
  | `(tactic| lookahead_off $t:term) => byTerm t false
  | `(tactic| contra) => g.contra goal
  | `(tactic| propagate) => Game.propagate goal
  | _ => throwUnsupportedSyntax

end Game

/-- Every tactic, on a goal that is not a lookahead goal. On a lookahead goal it defers to the
games (`throwUnsupportedSyntax`), so that the error of the game is the one reported. -/
def unknownGoal : Tactic := fun _ => do
  if (← goal? (← getMainTarget)).isSome then throwUnsupportedSyntax
  throwError "not a lookahead goal of a known game (`Lookahead.Solving R on off G` or \
    `Lookahead.Contra R on off`, with the rules `R` of a game registered with \
    `register_lookahead_game`):{indentExpr (← getMainTarget)}"

@[tactic lookaheadItemTac] def unknownItem : Tactic := unknownGoal
@[tactic lookaheadTermTac] def unknownTerm : Tactic := unknownGoal
@[tactic lookaheadOffItemTac] def unknownOffItem : Tactic := unknownGoal
@[tactic lookaheadOffTermTac] def unknownOffTerm : Tactic := unknownGoal
@[tactic contraTac] def unknownContra : Tactic := unknownGoal
@[tactic propagateTac] def unknownPropagate : Tactic := unknownGoal

/-! ### Showing the board in the goal -/

open PrettyPrinter Delaborator SubExpr

/-- Raw text in a goal: `Game.delab` puts the board here. -/
syntax (name := lookaheadBoard) "lookahead_board%" : term

/-- Print the text unchanged (a string literal would print with quotes and `\n`). -/
@[formatter Lookahead.Tactic.lookaheadBoard] def lookaheadBoard.formatter : Formatter := do
  let stx ← Syntax.MonadTraverser.getCur
  let .atom _ s := stx.getArg 0 | throwError "lookaheadBoard: bad syntax"
  Formatter.push (Format.text s)
  Syntax.MonadTraverser.goLeft

@[parenthesizer Lookahead.Tactic.lookaheadBoard] def lookaheadBoard.parenthesizer : Parenthesizer :=
  Syntax.MonadTraverser.goLeft

/-- Show a goal of `g` as its board, under the heading `g.name` (with ", find a
contradiction" in a contradiction goal). Fails on other goals, which then print as usual. Use
`set_option pp.raw true` to see the term. -/
def Game.delab (g : Game) : Delab := do
  let some goal ← g.goal? (← getExpr) | failure
  let text ← g.board goal.rules goal.on goal.off
  let heading := if goal.solving then g.name else g.name ++ ", find a contradiction"
  return ⟨mkNode ``lookaheadBoard #[Syntax.atom .none (heading ++ "\n" ++ text)]⟩

/-! ### Registering a game -/

/-- `register_lookahead_game g` (with `g : Lookahead.Tactic.Game`) makes the lookahead tactics
work on the goals of `g`, and shows them as the board. -/
macro "register_lookahead_game " g:ident : command => do
  let kinds := #[``lookaheadItemTac, ``lookaheadTermTac, ``lookaheadOffItemTac,
    ``lookaheadOffTermTac, ``contraTac, ``propagateTac]
  let mut cmds : Array (TSyntax `command) := #[]
  for k in kinds do
    let name := mkIdent (g.getId.str s!"run_{k.getString!}")
    cmds := cmds.push (← `(@[tactic $(mkIdent k)] def $name : Lean.Elab.Tactic.Tactic :=
      Lookahead.Tactic.Game.run $g))
  let solving := mkIdent (g.getId.str "delabSolving")
  let contra := mkIdent (g.getId.str "delabContra")
  cmds := cmds.push (← `(@[delab $(mkIdent `app.Lookahead.Solving)]
    def $solving : Lean.PrettyPrinter.Delaborator.Delab := Lookahead.Tactic.Game.delab $g))
  cmds := cmds.push (← `(@[delab $(mkIdent `app.Lookahead.Contra)]
    def $contra : Lean.PrettyPrinter.Delaborator.Delab := Lookahead.Tactic.Game.delab $g))
  return ⟨mkNullNode cmds⟩

/-- A cell written as the boards label it: column letter `a`, `b`, … then row number from 1,
like `b3` or `a10`. Returns `(row, column)` counted from 0. -/
def parseCell (c : TSyntax `ident) (rows cols : Nat) : MetaM (Nat × Nat) := do
  let s := c.getId.eraseMacroScopes.toString.toLower.toList
  let bad {α} : MetaM α := throwErrorAt c
    "expected a cell: column a–{Char.ofNat ('a'.toNat + cols - 1)} then row 1–{rows}, like `b3`"
  let some ch := s.head? | bad
  let x := ch.toNat - 'a'.toNat
  let digits := s.tail
  unless 'a' ≤ ch && x < cols && !digits.isEmpty && digits.all Char.isDigit do bad
  let r := (String.ofList digits).toNat! - 1
  unless 1 ≤ (String.ofList digits).toNat! && r < rows do bad
  return (r, x)

end Lookahead.Tactic
