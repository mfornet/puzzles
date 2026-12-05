import Lean
import Puzzles.Check
import Puzzles.SudokuSolving

/-!
# Tactics for step-by-step sudoku answers

    def answer : Challenge := by
      sudoku_start
      sudoku_finish

`sudoku_start` leaves the grid of the claim open and places every clue: the clue on, the
other digits of its cell off, and its digit off in the other cells of its row, column and box.
`sudoku_finish` reads the grid from the marks as a `Sudoku.grid "…"` literal. So the answer
has the shape `#check_answer` requires, and a `def` that does not reach `sudoku_finish` does
not compile.

Cells are named as the board panel labels them: column letter `a`–`i` (left to right), then
row `1`–`9` (top to bottom). `b3 -> 4` is the digit 4 in column b, row 3.

To prove a digit in a cell, `sudoku_lookahead b3 -> 4` first asks for a contradiction from
marking it off, then continues with it placed (like a clue):

    sudoku_lookahead a1 -> 5
    · sudoku_contra

`sudoku_lookahead_off b3 -> 4` is the other way round: a contradiction from placing it, then
continue with it marked off.

When `sudoku_contra` alone closes the contradiction, `sudoku_lookahead! b3 -> 4` and
`sudoku_lookahead_off! b3 -> 4` do it in one line.

All four also take the item as a term `i : Cell × Digit` counted from 0, as the lemmas use it:
`sudoku_lookahead ((2, 1), 3)` is `sudoku_lookahead b3 -> 4`.

`sudoku_start_none` starts a proof that there is no solution: the goal is a contradiction
from the clues, closed by the same steps and `sudoku_contra`.

While solving, the goals `Sudoku.Solving c m f` and `Sudoku.Contra c m` are shown as the
board of marks `m`.

## Speed

The marks are always two bitmasks (`Sudoku.Marks.ofBits on off`, shown as two big numbers).
Starting, placing and marking off compute the new bitmasks with a few operations on numbers
(`Sudoku.Marks.placeOn`, `placeOff`, `markOff`), which the kernel checks natively: a lookahead
costs milliseconds, however long the solve. The tactics compute those numbers, and read the
board for `sudoku_contra`, the goal display and the panel, directly from the literals, without
compiling anything. The clues are read from their string once, as a number
(`Sudoku.Clues.ofString_list`), and the goal keeps them as `Sudoku.Clues.ofNat n` from then on.
`sudoku_finish` reads the final grid as a number too, and checks it on bitmasks: its items are
the bits marked on, every other bit is off, and no item rules out another (one number operation
per cell). Typical costs: `sudoku_start` and `sudoku_finish` about 50 ms, a lookahead with
its contradiction under 10 ms. `sudoku_propagate` (also as
`sudoku_cells` and `peer_elimination`) re-places every digit that is on, also with operations on
numbers; placing makes it unnecessary in a normal solve. Only `sudoku_normalize`, needed after
applying a step lemma on marks by hand (`apply Sudoku.Solving.cells`), reads the board item by
item (about a second).
-/

open Lean Elab Tactic Meta

namespace Sudoku.Tactic

/-- The number `k` of a literal `(k : α)` (`OfNat.ofNat`) or a raw literal. -/
def litNat? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else e.rawNatLit?

/-- `f m` for marks `m`: computed directly when `m` is `Marks.ofBits` on literals (the usual
case), otherwise by compiling `fn m`, where `fn` is the constant of `f`. -/
def evalMarks (fn : Name) (f : Sudoku.Marks → String) (m : Expr) : MetaM String := do
  let m ← instantiateMVars m
  if m.isAppOfArity ``Sudoku.Marks.ofBits 2 then
    if let (some on, some off) := (litNat? (m.getArg! 0), litNat? (m.getArg! 1)) then
      return f (Sudoku.Marks.ofBits on off)
  Puzzles.Check.evalString (mkApp (mkConst fn) m)

end Sudoku.Tactic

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
    let s ← Sudoku.Tactic.evalMarks ``Sudoku.Marks.encode Sudoku.Marks.encode m
    let (on, off, _) := s.foldl (init := (0, 0, 1)) fun (on, off, b) ch =>
      match ch with
      | '1' => (on + b, off, 2 * b)
      | '0' => (on, off + b, 2 * b)
      | _ => (on, off, 2 * b)
    let lem := mkIdent thm
    evalTactic (← `(tactic| refine $lem $(Syntax.mkNumLit (toString on))
      $(Syntax.mkNumLit (toString off)) (by decide +kernel) ?_))

namespace Sudoku.Tactic

/-- The item `((r, x), d)` of a literal expression. -/
def litItem? (e : Expr) : Option (Sudoku.Cell × Sudoku.Digit) := do
  guard (e.isAppOfArity ``Prod.mk 4)
  let k := e.getArg! 2
  guard (k.isAppOfArity ``Prod.mk 4)
  let r ← litNat? (k.getArg! 2)
  let x ← litNat? (k.getArg! 3)
  let d ← litNat? (e.getArg! 3)
  guard (r < 9 && x < 9 && d < 9)
  return ((Fin.ofNat 9 r, Fin.ofNat 9 x), Fin.ofNat 9 d)

/-- The value of `e` when it is a placing step on literals, computed without compiling. -/
def fastNat? (e : Expr) : Option Nat := do
  guard (e.getAppNumArgs == 2)
  let i ← litItem? (e.getArg! 0)
  let v ← litNat? (e.getArg! 1)
  match e.getAppFn.constName? with
  | some ``Sudoku.Marks.placeOn => some (Sudoku.Marks.placeOn i v)
  | some ``Sudoku.Marks.placeOff => some (Sudoku.Marks.placeOff i v)
  | some ``Sudoku.Marks.markOff => some (Sudoku.Marks.markOff i v)
  | _ => none

/-- Close every goal `?n = e` with `?n` an unassigned number: evaluate `e` (compiled), set
`?n` to the result, and check the equation with `decide +kernel`, where it costs a few
operations on numbers. Drop the goals of the numbers themselves. -/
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
      let n ← match fastNat? rhs with
        | some n => pure n
        | none =>
          let s ← Puzzles.Check.evalString (← mkAppM ``toString #[rhs])
          let some n := s.toNat? | throwError "solveNumberGoals: not a number: {s}"
          pure n
      lhs.mvarId!.assign (mkNatLit n)
      let gs ← Term.withSynthesize <| g.withContext do
        setGoals [g]
        evalTactic (← `(tactic| decide +kernel))
        getGoals
      unless gs.isEmpty do throwError "solveNumberGoals: goals left"
      progress := true
  setGoals (← goals.filterM fun g => return !(← g.isAssigned))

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

/-- The marks of a `Solving` or `Contra` goal, and whether it is `Solving`. -/
def goalMarks : TacticM (Expr × Bool) := do
  let ty ← instantiateMVars (← getMainTarget)
  match ty.getAppFn.constName?, ty.getAppNumArgs with
  | some ``Sudoku.Solving, 3 => return (ty.getArg! 1, true)
  | some ``Sudoku.Contra, 2 => return (ty.getArg! 1, false)
  | _, _ => throwError "not a `Sudoku.Solving` or `Sudoku.Contra` goal"

end Sudoku.Tactic

/-- Place again every digit marked on, over the whole board: mark off the other digits of
its cell, and its digit in the other cells of its row, column and box
(`Sudoku.Solving.propagate_bits`). Placing already does this for the digit it places, so this
is only needed after steps that mark digits on without placing them. -/
elab "sudoku_propagate" : tactic => do
  evalTactic (← `(tactic| sudoku_normalize))
  let thm := if (← Sudoku.Tactic.goalMarks).2 then ``Sudoku.Solving.propagate_bits
    else ``Sudoku.Contra.propagate_bits
  evalTactic (← `(tactic| refine $(mkIdent thm) ?_ ?_ ?_ ?_ ?_))
  Sudoku.Tactic.solveNumberGoals

/-- The cells step: in every cell with a digit marked on, mark the other digits off. Done as
`sudoku_propagate`, which also marks off peers. -/
macro "sudoku_cells" : tactic => `(tactic| sudoku_propagate)

/-- The peers step: mark digit `d` off in every cell that has a peer (same row, column or box)
with `d` marked on. Done as `sudoku_propagate`, which also marks off the cell's other digits. -/
macro "peer_elimination" : tactic => `(tactic| sudoku_propagate)

/-- Turn the goal `Answer (Sudoku.puzzle c)` into `Sudoku.Solving c m ?sol`, with the
clues placed in `m`. -/
syntax (name := sudokuStart) "sudoku_start" : tactic

elab_rules : tactic
  | `(tactic| sudoku_start) => do
    let c := (← whnfR (← getMainTarget)).appArg!.appArg!
    let hc ← Sudoku.Tactic.cluesEqTerm c
    evalTactic (← `(tactic| refine ⟨.unique ?sol, Sudoku.Solving.start_bits _ ?_ ?_ $hc ?_ ?_ ?_⟩))
    -- `?sol` is filled in by `sudoku_finish`; hide it from the goal list.
    setGoals (← (← getGoals).filterM fun g => return (← g.getTag).eraseMacroScopes != `sol)
    Sudoku.Tactic.solveNumberGoals

/-- Close `Sudoku.Solving c m ?sol` when every cell has a digit marked on: fill in `?sol`
with the marked grid and check it with `decide +kernel`. -/
syntax (name := sudokuFinish) "sudoku_finish" : tactic

elab_rules : tactic
  | `(tactic| sudoku_finish) => do
    evalTactic (← `(tactic| sudoku_normalize))
    let ty ← instantiateMVars (← getMainTarget)
    let_expr Sudoku.Solving _ m _ := ty | throwError "sudoku_finish: not a `Sudoku.Solving` goal"
    let s ← Sudoku.Tactic.evalMarks ``Sudoku.Marks.render Sudoku.Marks.render m
    if s.contains '.' then
      throwError "sudoku_finish: the board is not complete yet:\n{s}"
    let lit := Syntax.mkStrLit s
    let chars ← Sudoku.Tactic.charListTerm s
    let n := Syntax.mkNumLit (toString (Sudoku.Clues.listNat s.toList))
    -- After `sudoku_start` the clues are already a number; otherwise read them first.
    unless (ty.getArg! 0).isAppOfArity ``Sudoku.Clues.ofNat 1 do
      let hc ← Sudoku.Tactic.cluesEqTerm (ty.getArg! 0)
      evalTactic (← `(tactic| refine Sudoku.Solving.ofNat_clues _ $hc ?_))
    evalTactic (← `(tactic| refine Sudoku.Solving.finish_fast $lit $chars rfl $n _
      (by decide +kernel) ?_ ?_ ?_ ?_))
    Sudoku.Tactic.solveNumberGoals
    evalTactic (← `(tactic| all_goals decide +kernel))

/-- Start a proof that there is no solution: the goal is `Sudoku.Contra c m` with the clues
placed in `m`. -/
elab "sudoku_start_none" : tactic => do
  let c := (← whnfR (← getMainTarget)).appArg!.appArg!
  let hc ← Sudoku.Tactic.cluesEqTerm c
  evalTactic (← `(tactic| refine ⟨.none, Sudoku.Contra.none_bits _ ?_ ?_ $hc ?_ ?_ ?_⟩))
  Sudoku.Tactic.solveNumberGoals

/-- An item as the board labels it: the cell as column letter `a`–`i` and row `1`–`9`, then
the digit `1`–`9`. `b3 -> 4` is digit 4 in row 3, column b: the item `((2, 1), 3)`. -/
syntax sudokuItem := ident " -> " num

namespace Sudoku.Tactic

/-- The item `((r, x), d)` (counted from 0) written as `b3 -> 4`. -/
def itemTerm : TSyntax ``sudokuItem → TacticM Term
  | `(sudokuItem| $c:ident -> $d:num) => do
    let cs := c.getId.eraseMacroScopes.toString.toLower.toList
    unless cs.length == 2 && 'a' ≤ cs[0]! && cs[0]! ≤ 'i' && '1' ≤ cs[1]! && cs[1]! ≤ '9' do
      throwErrorAt c "expected a cell: column a–i then row 1–9, like `b3`"
    unless 1 ≤ d.getNat && d.getNat ≤ 9 do throwErrorAt d "expected a digit 1–9"
    let x := cs[0]!.toNat - 'a'.toNat
    let r := cs[1]!.toNat - '1'.toNat
    `((($(quote r), $(quote x)), $(quote (d.getNat - 1))))
  | _ => throwUnsupportedSyntax

/-- `sudoku_lookahead` (`off := false`) or `sudoku_lookahead_off` (`off := true`) on item `i`. -/
def lookahead (off : Bool) (i : Term) : TacticM Unit := do
  evalTactic (← `(tactic| sudoku_normalize))
  let thm := match (← goalMarks).2, off with
    | true, false => ``Sudoku.Solving.lookahead_bits
    | false, false => ``Sudoku.Contra.lookahead_bits
    | true, true => ``Sudoku.Solving.lookahead_off_bits
    | false, true => ``Sudoku.Contra.lookahead_off_bits
  evalTactic (← `(tactic| refine $(mkIdent thm) $i ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  solveNumberGoals

end Sudoku.Tactic

/-- `sudoku_lookahead b3 -> 4` proves digit 4 in cell b3 (column b, row 3). First goal: a
contradiction (`Sudoku.Contra`) with that digit marked off. Second goal: the current goal with
it placed (on, and the items it rules out off). Works in `Sudoku.Solving` and in
`Sudoku.Contra` goals, so lookaheads can be nested. -/
elab (priority := high) "sudoku_lookahead " i:sudokuItem : tactic => do
  Sudoku.Tactic.lookahead false (← Sudoku.Tactic.itemTerm i)

/-- `sudoku_lookahead i` with the item as a term `i : Cell × Digit`, counted from 0:
`sudoku_lookahead ((2, 1), 3)` is `sudoku_lookahead b3 -> 4`. -/
elab "sudoku_lookahead " i:term : tactic => Sudoku.Tactic.lookahead false i

/-- `sudoku_lookahead_off b3 -> 4` proves digit 4 not in cell b3. First goal: a contradiction
(`Sudoku.Contra`) with that digit placed. Second goal: the current goal with it marked off.
Works in `Sudoku.Solving` and in `Sudoku.Contra` goals. -/
elab (priority := high) "sudoku_lookahead_off " i:sudokuItem : tactic => do
  Sudoku.Tactic.lookahead true (← Sudoku.Tactic.itemTerm i)

/-- `sudoku_lookahead_off i` with the item as a term `i : Cell × Digit`, counted from 0. -/
elab "sudoku_lookahead_off " i:term : tactic => Sudoku.Tactic.lookahead true i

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
    let s ← Sudoku.Tactic.evalMarks ``Sudoku.Marks.encode Sudoku.Marks.encode m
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

/-- `sudoku_lookahead! b3 -> 4`: `sudoku_lookahead b3 -> 4`, closing the contradiction goal
with `sudoku_contra` right away. Fails if `sudoku_contra` does. -/
macro (priority := high) "sudoku_lookahead! " i:sudokuItem : tactic =>
  `(tactic| (sudoku_lookahead $i:sudokuItem; sudoku_contra))

/-- `sudoku_lookahead! i` with the item as a term `i : Cell × Digit`, counted from 0. -/
macro "sudoku_lookahead! " i:term : tactic =>
  `(tactic| (sudoku_lookahead $i:term; sudoku_contra))

/-- `sudoku_lookahead_off! b3 -> 4`: `sudoku_lookahead_off b3 -> 4`, closing the
contradiction goal with `sudoku_contra` right away. Fails if `sudoku_contra` does. -/
macro (priority := high) "sudoku_lookahead_off! " i:sudokuItem : tactic =>
  `(tactic| (sudoku_lookahead_off $i:sudokuItem; sudoku_contra))

/-- `sudoku_lookahead_off! i` with the item as a term `i : Cell × Digit`, counted from 0. -/
macro "sudoku_lookahead_off! " i:term : tactic =>
  `(tactic| (sudoku_lookahead_off $i:term; sudoku_contra))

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
  let s ← Sudoku.Tactic.evalMarks ``Sudoku.Marks.board Sudoku.Marks.board m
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
