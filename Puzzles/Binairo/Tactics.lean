import Lean
import Puzzles.Lookahead.Tactic
import Puzzles.Binairo.Solving

/-!
# Tactics for step-by-step Binairo+ answers

    def answer : Challenge := by
      binairo_start
      lookahead! c1 -> 0
      …
      binairo_finish

`binairo_start` leaves the coloring of the claim open and marks the given cells.
`binairo_finish` reads the coloring from the marks as a `Binairo.grid "…"` literal and checks
it. `binairo_start_none` starts a proof that there is no solution instead: the goal is a
contradiction from the givens.

In between, the game-independent tactics of `Puzzles.Lookahead.Tactic` work. Cells are named
as the board labels them: column letter (`a` is the leftmost), then row number (`1` is the
top). `b3 -> 1` says cell b3 is black, `b3 -> 0` that it is white:

* `lookahead b3 -> 1` proves b3 is black: first a contradiction with b3 white, then the
  current goal with b3 black;
* `lookahead_off b3 -> 1` proves b3 is not black, the other way round;
* `lookahead! b3 -> 1` closes the contradiction with `contra` right away.

`contra` finds a cell marked both colors (against a given cell), a broken `=` or `x`, three
consecutive cells of one color, or more than half of a row or column in one color.

The goal shows the board: `●` black, `○` white, `·` unknown, with the signs between cells.
-/

open Lean Elab Tactic Meta Lookahead.Tactic

namespace Binairo.Tactic

/-- A board as the tactics read it from `@Binairo.rules rows cols (Spec.ofPacked p)`. -/
structure Board where
  rows : Nat
  cols : Nat
  p : Packed

/-- Read the board of rules `R`, when its spec is given by numerals (after `binairo_start`). -/
def readRules? (R : Expr) : Option Board := do
  guard (R.isAppOfArity ``Binairo.rules 3)
  let rows ← litNat? (R.getArg! 0)
  let cols ← litNat? (R.getArg! 1)
  let s := R.getArg! 2
  guard (s.isAppOfArity ``Binairo.Spec.ofPacked 3)
  let p := (s.getArg! 2).consumeMData
  guard (p.isAppOfArity ``Binairo.Packed.mk 6)
  let n (i : Nat) := litNat? (p.getArg! i)
  return ⟨rows, cols, ⟨← n 0, ← n 1, ← n 2, ← n 3, ← n 4, ← n 5⟩⟩

def readRules (R : Expr) : MetaM Board := do
  let some b := readRules? R
    | throwError "binairo: the spec is not given by numbers; start with `binairo_start`"
  return b

namespace Board

variable (b : Board)

def bit (r c : Nat) : Nat := r * b.cols + c

/-- The color of cell `(r, c)` in the marks: `some true` black, `some false` white. -/
def color (on off r c : Nat) : Option Bool :=
  if on.testBit (b.bit r c) then some true
  else if off.testBit (b.bit r c) then some false else none

/-- The sign to the right of `(r, c)`, as `Spec.right`. -/
def right (r c : Nat) : Option Bool :=
  if c + 1 < b.cols then
    if b.p.sameRight.testBit (b.bit r c) then some true
    else if b.p.diffRight.testBit (b.bit r c) then some false else none
  else none

/-- The sign below `(r, c)`, as `Spec.down`. -/
def down (r c : Nat) : Option Bool :=
  if r + 1 < b.rows then
    if b.p.sameDown.testBit (b.bit r c) then some true
    else if b.p.diffDown.testBit (b.bit r c) then some false else none
  else none

def signChar : Option Bool → Char
  | some true => '='
  | some false => 'x'
  | none => ' '

/-- The board as text: `●` black, `○` white, `·` unknown, `!` both, with the signs. -/
def text (on off : Nat) : String :=
  let pad (s : String) (n : Nat) := "".pushn ' ' (n - s.length) ++ s
  let cell (r c : Nat) : Char :=
    if on.testBit (b.bit r c) && off.testBit (b.bit r c) then '!'
    else match b.color on off r c with
      | some true => '●' | some false => '○' | none => '·'
  let header := "    " ++ " ".intercalate ((List.range b.cols).map fun c =>
    String.singleton (Char.ofNat ('a'.toNat + c)))
  let cellLine (r : Nat) := pad (toString (r + 1)) 2 ++ "  " ++ String.ofList
    ((List.range b.cols).flatMap fun c =>
      cell r c :: (if c + 1 < b.cols then [signChar (b.right r c)] else []))
  let signLine (r : Nat) := "    " ++ String.ofList
    ((List.range b.cols).flatMap fun c => [signChar (b.down r c), ' '])
  let lines := header :: (List.range b.rows).flatMap fun r =>
    cellLine r :: (if r + 1 < b.rows then [signLine r] else [])
  -- No trailing spaces, so the board can be pasted into a `#guard_msgs` test.
  "\n".intercalate <| lines.map fun l => String.ofList (l.toList.reverse.dropWhile (· == ' ')).reverse

/-- The coloring of complete marks as `rows * cols` characters `0`/`1`, `.` where unknown. -/
def coloring (on off : Nat) : String :=
  String.ofList <| (List.range b.rows).flatMap fun r => (List.range b.cols).map fun c =>
    match b.color on off r c with
    | some true => '1' | some false => '0' | none => '.'

/-- The cell `(r, c)` as a term. -/
def cellTerm (r c : Nat) : MetaM Term :=
  `((($(num r), $(num c)) : Binairo.Cell $(num b.rows) $(num b.cols)))

/-- A contradiction in the marks, as a proof with `?_` for its checks. -/
def findContra (on off : Nat) : MetaM (Option Term) := do
  let R := List.range b.rows
  let C := List.range b.cols
  let color := b.color on off
  -- A broken sign.
  for r in R do
    for c in C do
      if let some v := b.right r c then
        if let (some x, some y) := (color r c, color r (c + 1)) then
          if (x == y) != v then
            return some (← `(Binairo.Contra.right $(num r) $(num c) ?_ $(boolTerm v)
              $(boolTerm x) $(boolTerm y) ?_ ?_ ?_ ?_))
      if let some v := b.down r c then
        if let (some x, some y) := (color r c, color (r + 1) c) then
          if (x == y) != v then
            return some (← `(Binairo.Contra.down $(num r) $(num c) ?_ $(boolTerm v)
              $(boolTerm x) $(boolTerm y) ?_ ?_ ?_ ?_))
  -- Three in a row.
  for r in R do
    for c in C do
      if let some v := color r c then
        if c + 2 < b.cols && color r (c + 1) == some v && color r (c + 2) == some v then
          return some (← `(Binairo.Contra.three_row $(num r) $(num c) ?_ $(boolTerm v) ?_ ?_ ?_))
        if r + 2 < b.rows && color (r + 1) c == some v && color (r + 2) c == some v then
          return some (← `(Binairo.Contra.three_col $(num r) $(num c) ?_ $(boolTerm v) ?_ ?_ ?_))
  -- More than half of a row or column in one color.
  for v in [true, false] do
    for r in R do
      if b.cols < 2 * (C.filter fun c => color r c == some v).length then
        return some (← `(Binairo.Contra.row_excess $(num r) $(boolTerm v) ?_))
    for c in C do
      if b.rows < 2 * (R.filter fun r => color r c == some v).length then
        return some (← `(Binairo.Contra.col_excess $(num c) $(boolTerm v) ?_))
  return none

end Board

/-- Binairo+ for the lookahead tactics. -/
def game : Game where
  rules := ``Binairo.rules
  name := "binairo"
  parseItem R c n := do
    let b ← readRules R
    let (r, x) ← parseCell c b.rows b.cols
    unless n.getNat ≤ 1 do throwErrorAt n "expected a color: 1 (black) or 0 (white)"
    return (← b.cellTerm r x, b.bit r x, n.getNat == 1)
  itemTerm R k := do
    let b ← readRules R
    b.cellTerm (k / b.cols) (k % b.cols)
  findContra R on off := do (← readRules R).findContra on off
  board R on off := do return (← readRules R).text on off

end Binairo.Tactic

register_lookahead_game Binairo.Tactic.game

namespace Binairo.Tactic

/-- The picture `str` and the dimensions of a spec defined as `Spec.ofString str` (possibly
behind definitions, like a challenge's `spec`). -/
partial def specString (s : Expr) : MetaM (String × Nat × Nat) := do
  let s ← instantiateMVars s
  if s.isAppOfArity ``Binairo.Spec.ofString 3 then
    if let (some rows, some cols, .lit (.strVal str)) :=
        (litNat? (s.getArg! 0), litNat? (s.getArg! 1), s.getArg! 2) then
      return (str, rows, cols)
  let some s' ← unfoldDefinition? s
    | throwError "the spec is not given as `Binairo.Spec.ofString \"…\"`: {s}"
  specString s'

/-- A proof of `s = Spec.ofPacked p` for a spec given as a picture (`Spec.ofString_eq`). -/
def specEqTerm (s : Expr) : TermElabM Term := do
  let (str, rows, cols) ← specString s
  let p := Binairo.Packed.ofList rows cols str.toList
  let chars ← Term.exprToSyntax (toExpr str.toList)
  `(Binairo.Spec.ofString_eq _ $chars (Binairo.Packed.mk $(num p.black) $(num p.white)
      $(num p.sameRight) $(num p.diffRight) $(num p.sameDown) $(num p.diffDown))
    rfl (by decide +kernel))

/-- The spec of the goal `Answer (Binairo.puzzle s)`. -/
def goalSpec : TacticM Expr := do
  let ty ← whnfR (← getMainTarget)
  let P := if ty.isAppOfArity ``Answer 1 then ty.appArg! else ty
  unless P.isAppOfArity ``Binairo.puzzle 3 do
    throwError "not a Binairo+ challenge (`Answer (Binairo.puzzle s)`):{indentExpr ty}"
  return P.appArg!

end Binairo.Tactic

/-- Turn the goal `Answer (Binairo.puzzle s)` into a lookahead goal with the given cells marked,
leaving the coloring of the claim to `binairo_finish`. -/
elab "binairo_start" : tactic => do
  let hp ← Binairo.Tactic.specEqTerm (← Binairo.Tactic.goalSpec)
  withDeepRecursion <|
    evalTactic (← `(tactic| refine ⟨.unique ?sol, Binairo.start _ $hp ?_ ?_ ?_ ?_ ?_⟩))
  -- `?sol` is filled in by `binairo_finish`; hide it from the goal list.
  setGoals (← (← getGoals).filterM fun g => return (← g.getTag).eraseMacroScopes != `sol)
  solveNumberGoals
  (← getMainGoal).setTag .anonymous

/-- Start a proof that there is no solution: the goal is a contradiction from the givens. -/
elab "binairo_start_none" : tactic => do
  let hp ← Binairo.Tactic.specEqTerm (← Binairo.Tactic.goalSpec)
  withDeepRecursion <|
    evalTactic (← `(tactic| refine ⟨.none, Binairo.start_none _ $hp ?_ ?_ ?_ ?_ ?_⟩))
  solveNumberGoals
  (← getMainGoal).setTag .anonymous

/-- Close the solving goal when every cell is marked: fill in the coloring of the claim with
the marked one and check it with `decide +kernel`. -/
elab "binairo_finish" : tactic => do
  let some goal ← Binairo.Tactic.game.goal? (← getMainTarget)
    | throwError "binairo_finish: not a binairo goal"
  unless goal.solving do throwError "binairo_finish: this is a contradiction goal"
  let b ← Binairo.Tactic.readRules goal.rules
  let s := b.coloring goal.on goal.off
  if s.contains '.' then
    throwError "binairo_finish: the board is not complete yet:\n{b.text goal.on goal.off}"
  let chars ← Term.exprToSyntax (toExpr s.toList)
  let n := Packed.bits (· == '1') s.toList
  evalTactic (← `(tactic| refine Binairo.finish $(Syntax.mkStrLit s) $chars rfl $(num n)
    (by decide +kernel) ?_ ?_))
  evalTactic (← `(tactic| all_goals decide +kernel))
