import Lean
import Puzzles.Check
import Puzzles.SudokuSolving

/-!
# Tactics for step-by-step sudoku answers

    def answer : Challenge := by
      sudoku_start
      sudoku_finish

`sudoku_start` leaves the grid of the claim open, marks the clues and applies the cells step
(`sudoku_cells`) and the peers step (`peer_elimination`); `sudoku_finish`
reads the grid from the marks as a `Sudoku.grid "…"` literal. So the answer has the shape
`#check_answer` requires, and a `def` that does not reach `sudoku_finish` does not compile.

To prove an item `i` on, `sudoku_lookahead i` first asks for a contradiction from marking
it off, then continues with it marked on. Both goals start with the cells and peers steps
applied:

    sudoku_lookahead ((0, 0), 4)   -- digit 5 (digits are stored 0..8)
    · sudoku_contra

`sudoku_lookahead_off i` is the other way round: a contradiction from marking `i` on, then
continue with it marked off.

When `sudoku_contra` alone closes the contradiction, `sudoku_lookahead! i` and
`sudoku_lookahead_off! i` do it in one line.

`sudoku_start_none` starts a proof that there is no solution: the goal is a contradiction
from the clues, closed by the same steps and `sudoku_contra`.

While solving, the goals `Sudoku.Solving c m f` and `Sudoku.Contra c m` are shown as the
board of marks `m`.
-/

open Lean Elab Tactic Meta

/-- Replace the marks of a `Sudoku.Solving` or `Sudoku.Contra` goal by the same marks stored
as bitmasks (`Sudoku.Marks.ofBits`), so that later steps start from a term that is cheap to
evaluate. Does nothing if the marks are already bitmasks. -/
syntax (name := sudokuNormalize) "sudoku_normalize" : tactic

elab_rules : tactic
  | `(tactic| sudoku_normalize) => do
    let ty ← instantiateMVars (← getMainTarget)
    let (m, thm) ← match ty.getAppFn.constName?, ty.getAppNumArgs with
      | some ``Sudoku.Solving, 3 => pure (ty.getArg! 1, ``Sudoku.Solving.normalize)
      | some ``Sudoku.Contra, 2 => pure (ty.getArg! 1, ``Sudoku.Contra.normalize)
      | _, _ => throwError "sudoku_normalize: not a `Sudoku.Solving` or `Sudoku.Contra` goal"
    if m.isAppOf ``Sudoku.Marks.ofBits then return
    let s ← Puzzles.Check.evalString (mkApp (mkConst ``Sudoku.Marks.encode) m)
    let (on, off, _) := s.foldl (init := (0, 0, 1)) fun (on, off, b) ch =>
      match ch with
      | '1' => (on + b, off, 2 * b)
      | '0' => (on, off + b, 2 * b)
      | _ => (on, off, 2 * b)
    let lem := mkIdent thm
    evalTactic (← `(tactic| refine $lem $(Syntax.mkNumLit (toString on))
      $(Syntax.mkNumLit (toString off)) (by decide +kernel) ?_))

/-- The cells step (`Sudoku.Solving.cells` or `Sudoku.Contra.cells`): in every cell with a
digit marked on, mark the other digits off. Then `sudoku_normalize`. -/
macro "sudoku_cells" : tactic =>
  `(tactic| ((first | apply Sudoku.Solving.cells | apply Sudoku.Contra.cells); sudoku_normalize))

/-- The peers step (`Sudoku.Solving.peers` or `Sudoku.Contra.peers`): mark digit `d` off in
every cell that has a peer (same row, column or box) with `d` marked on. Then
`sudoku_normalize`. -/
macro "peer_elimination" : tactic =>
  `(tactic| ((first | apply Sudoku.Solving.peers | apply Sudoku.Contra.peers); sudoku_normalize))

/-- Turn the goal `Answer (Sudoku.puzzle c)` into `Sudoku.Solving c m ?sol`, with the
clues marked in `m` and the cells and peers steps applied. -/
syntax (name := sudokuStart) "sudoku_start" : tactic

elab_rules : tactic
  | `(tactic| sudoku_start) => do
    evalTactic (← `(tactic| refine ⟨.unique ?sol, Sudoku.Solving.start ?_⟩))
    -- `?sol` is filled in by `sudoku_finish`; hide it from the goal list.
    setGoals (← (← getGoals).filterM fun g => return (← g.getTag).eraseMacroScopes != `sol)
    evalTactic (← `(tactic| apply Sudoku.Solving.clues))
    evalTactic (← `(tactic| sudoku_normalize))
    evalTactic (← `(tactic| sudoku_cells))
    evalTactic (← `(tactic| peer_elimination))

/-- Close `Sudoku.Solving c m ?sol` when every cell has a digit marked on: fill in `?sol`
with the marked grid and check it with `decide +kernel`. -/
syntax (name := sudokuFinish) "sudoku_finish" : tactic

elab_rules : tactic
  | `(tactic| sudoku_finish) => do
    let ty ← instantiateMVars (← getMainTarget)
    let_expr Sudoku.Solving _ m _ := ty | throwError "sudoku_finish: not a `Sudoku.Solving` goal"
    let s ← Puzzles.Check.evalString (mkApp (mkConst ``Sudoku.Marks.render) m)
    if s.contains '.' then
      throwError "sudoku_finish: the board is not complete yet:\n{s}"
    let lit := Syntax.mkStrLit s
    evalTactic (← `(tactic| (refine Sudoku.Solving.finish (f := Sudoku.grid $lit) ?_ ?_
                               <;> decide +kernel)))

/-- Start a proof that there is no solution: the goal is `Sudoku.Contra c m` with the clues
marked in `m` and the cells and peers steps applied. -/
macro "sudoku_start_none" : tactic =>
  `(tactic| (
    refine ⟨.none, Sudoku.Contra.none ?_⟩
    apply Sudoku.Contra.clues
    sudoku_normalize
    sudoku_cells
    peer_elimination))

/-- `sudoku_lookahead i` proves item `i : Cell × Digit` on. First goal: a contradiction
(`Sudoku.Contra`) with `i` marked off. Second goal: the current goal with `i` marked on.
Both goals start with the cells and peers steps applied. Works in `Sudoku.Solving` and in
`Sudoku.Contra` goals, so lookaheads can be nested. -/
macro "sudoku_lookahead " i:term : tactic =>
  `(tactic| ((first
    | refine Sudoku.Solving.lookahead $i ?_ ?_
    | refine Sudoku.Contra.lookahead $i ?_ ?_) <;> (sudoku_cells; peer_elimination)))

/-- `sudoku_lookahead_off i` proves item `i : Cell × Digit` off. First goal: a contradiction
(`Sudoku.Contra`) with `i` marked on. Second goal: the current goal with `i` marked off.
Both goals start with the cells and peers steps applied. Works in `Sudoku.Solving` and in
`Sudoku.Contra` goals. -/
macro "sudoku_lookahead_off " i:term : tactic =>
  `(tactic| ((first
    | refine Sudoku.Solving.lookahead_off $i ?_ ?_
    | refine Sudoku.Contra.lookahead_off $i ?_ ?_) <;> (sudoku_cells; peer_elimination)))

/-! ### Finding a contradiction -/

namespace Sudoku.Tactic

/-- A contradiction found in the marks; cells as row and column, digits `0..8`. -/
inductive Rule where
  | noDigit (r x : Nat)
  | rowMissing (r d : Nat)
  | colMissing (x d : Nat)
  | boxMissing (b d : Nat)
  | peersClash (r₁ x₁ r₂ x₂ d : Nat)

/-- Look for a contradiction in marks encoded by `Marks.encode`. -/
def findRule (s : Array Char) : Option Rule :=
  let N := List.range 9
  let off (r x d : Nat) := s[(r * 9 + x) * 9 + d]! == '0'
  let on (r x d : Nat) := s[(r * 9 + x) * 9 + d]! == '1'
  let first {α} (l : List (Option α)) : Option α := (l.filterMap id).head?
  let peers (r₁ x₁ r₂ x₂ : Nat) :=
    (r₁, x₁) != (r₂, x₂) && (r₁ == r₂ || x₁ == x₂ || (r₁ / 3 == r₂ / 3 && x₁ / 3 == x₂ / 3))
  let cells := (List.range 81).map fun k => (k / 9, k % 9)
  first (cells.map fun (r, x) => if N.all (off r x) then some (.noDigit r x) else none)
  <|> first (N.flatMap fun r => N.map fun d =>
        if N.all (off r · d) then some (.rowMissing r d) else none)
  <|> first (N.flatMap fun x => N.map fun d =>
        if N.all (off · x d) then some (.colMissing x d) else none)
  <|> first (N.flatMap fun b => N.map fun d =>
        if N.all (fun i => off (b / 3 * 3 + i / 3) (b % 3 * 3 + i % 3) d)
        then some (.boxMissing b d) else none)
  <|> first (N.flatMap fun d => cells.flatMap fun (r₁, x₁) => cells.map fun (r₂, x₂) =>
        if peers r₁ x₁ r₂ x₂ && on r₁ x₁ d && on r₂ x₂ d
        then some (.peersClash r₁ x₁ r₂ x₂ d) else none)

end Sudoku.Tactic

/-- Close a `Sudoku.Contra c m` goal with a contradiction rule, found by evaluating `m`:
a cell with no digit left, a digit with no place left in a row, column or box, or two peer
cells with the same digit. -/
syntax (name := sudokuContra) "sudoku_contra" : tactic

elab_rules : tactic
  | `(tactic| sudoku_contra) => do
    let ty ← instantiateMVars (← getMainTarget)
    let_expr Sudoku.Contra _ m := ty | throwError "sudoku_contra: not a `Sudoku.Contra` goal"
    let s ← Puzzles.Check.evalString (mkApp (mkConst ``Sudoku.Marks.encode) m)
    let n (k : Nat) : Term := Syntax.mkNumLit (toString k)
    let some rule := Sudoku.Tactic.findRule s.toList.toArray
      | throwError "sudoku_contra: no contradiction found"
    let proof ← match rule with
      | .noDigit r x => `(Sudoku.Contra.no_digit ($(n r), $(n x)) ?_)
      | .rowMissing r d => `(Sudoku.Contra.row_missing $(n r) $(n d) ?_)
      | .colMissing x d => `(Sudoku.Contra.col_missing $(n x) $(n d) ?_)
      | .boxMissing b d => `(Sudoku.Contra.box_missing $(n b) $(n d) ?_)
      | .peersClash r₁ x₁ r₂ x₂ d =>
        `(Sudoku.Contra.peers_clash ($(n r₁), $(n x₁)) ($(n r₂), $(n x₂)) $(n d) ?_ ?_ ?_)
    evalTactic (← `(tactic| (refine $proof <;> decide +kernel)))

/-- `sudoku_lookahead! i`: `sudoku_lookahead i`, closing the contradiction goal with
`sudoku_contra` right away. Fails if `sudoku_contra` does. -/
macro "sudoku_lookahead! " i:term : tactic =>
  `(tactic| (sudoku_lookahead $i; sudoku_contra))

/-- `sudoku_lookahead_off! i`: `sudoku_lookahead_off i`, closing the contradiction goal with
`sudoku_contra` right away. Fails if `sudoku_contra` does. -/
macro "sudoku_lookahead_off! " i:term : tactic =>
  `(tactic| (sudoku_lookahead_off $i; sudoku_contra))

/-! ### Showing the board in the goal -/

open PrettyPrinter Delaborator SubExpr

/-- Raw text in a goal: `delabBoard` puts the board here. -/
syntax (name := sudokuBoard) "sudoku_board%" : term

/-- Print the text unchanged (a string literal would print with quotes and `\n`). -/
@[formatter sudokuBoard] def sudokuBoard.formatter : Formatter := do
  let stx ← Syntax.MonadTraverser.getCur
  let .atom _ s := stx.getArg 0 | throwError "sudokuBoard: bad syntax"
  Formatter.push (Format.text s)
  Syntax.MonadTraverser.goLeft

@[parenthesizer sudokuBoard] def sudokuBoard.parenthesizer : Parenthesizer :=
  Syntax.MonadTraverser.goLeft

/-- The board of marks `m` under a heading; fails when `m` cannot be evaluated. -/
def delabBoard (heading : String) (m : Expr) : DelabM Term := do
  guard (!m.hasFVar && !m.hasMVar)
  let s ← Puzzles.Check.evalString (mkApp (mkConst ``Sudoku.Marks.board) m)
  return ⟨mkNode ``sudokuBoard #[Syntax.atom .none (heading ++ "\n" ++ s)]⟩

/-- Show `Sudoku.Solving c m f` as the board of marks `m`. Falls back to the usual term
when `m` cannot be evaluated. Use `set_option pp.raw true` to see the term. -/
@[delab app.Sudoku.Solving]
def delabSolving : Delab := do
  let e ← getExpr
  guard (e.getAppNumArgs == 3)
  delabBoard "sudoku" (e.getArg! 1)

/-- Show `Sudoku.Contra c m` as the board of marks `m`. -/
@[delab app.Sudoku.Contra]
def delabContra : Delab := do
  let e ← getExpr
  guard (e.getAppNumArgs == 2)
  delabBoard "sudoku, find a contradiction" (e.getArg! 1)
