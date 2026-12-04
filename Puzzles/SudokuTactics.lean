import Lean
import Puzzles.Check
import Puzzles.SudokuSolving

/-!
# Tactics for step-by-step sudoku answers

    def answer : Challenge := by
      sudoku_start
      apply Sudoku.Solving.cells
      sudoku_finish

`sudoku_start` leaves the grid of the claim open and marks the clues; `sudoku_finish`
reads the grid from the marks as a `Sudoku.grid "…"` literal. So the answer has the shape
`#check_answer` requires, and a `def` that does not reach `sudoku_finish` does not compile.

While solving, the goal `Sudoku.Solving c m f` is shown as the board of marks `m`.
-/

open Lean Elab Tactic Meta

/-- Turn the goal `Answer (Sudoku.puzzle c)` into `Sudoku.Solving c m ?sol`, with the
clues marked in `m`. -/
syntax (name := sudokuStart) "sudoku_start" : tactic

elab_rules : tactic
  | `(tactic| sudoku_start) => do
    evalTactic (← `(tactic| refine ⟨.unique ?sol, Sudoku.Solving.start ?_⟩))
    -- `?sol` is filled in by `sudoku_finish`; hide it from the goal list.
    setGoals (← (← getGoals).filterM fun g => return (← g.getTag).eraseMacroScopes != `sol)
    evalTactic (← `(tactic| apply Sudoku.Solving.clues))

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

/-! ### Showing the board in the goal -/

open PrettyPrinter Delaborator SubExpr

/-- Raw text in a goal: `delabSolving` puts the board here. -/
syntax (name := sudokuBoard) "sudoku_board%" : term

/-- Print the text unchanged (a string literal would print with quotes and `\n`). -/
@[formatter sudokuBoard] def sudokuBoard.formatter : Formatter := do
  let stx ← Syntax.MonadTraverser.getCur
  let .atom _ s := stx.getArg 0 | throwError "sudokuBoard: bad syntax"
  Formatter.push (Format.text s)
  Syntax.MonadTraverser.goLeft

@[parenthesizer sudokuBoard] def sudokuBoard.parenthesizer : Parenthesizer :=
  Syntax.MonadTraverser.goLeft

/-- Show `Sudoku.Solving c m f` as the board of marks `m`. Falls back to the usual term
when `m` cannot be evaluated. Use `set_option pp.raw true` to see the term. -/
@[delab app.Sudoku.Solving]
def delabSolving : Delab := do
  let e ← getExpr
  guard (e.getAppNumArgs == 3)
  let m := e.getArg! 1
  guard (!m.hasFVar && !m.hasMVar)
  let s ← Puzzles.Check.evalString (mkApp (mkConst ``Sudoku.Marks.board) m)
  return ⟨mkNode ``sudokuBoard #[Syntax.atom .none ("sudoku\n" ++ s)]⟩
