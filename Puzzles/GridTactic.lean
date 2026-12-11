import Lean
import Puzzles.Grid

/-!
# `decide_picture`: deciding a statement about puzzles drawn as text

The kernel reads a string literal slowly, and a definition like
`Slitherlink.loop s := let p := Picture.lines s; fun e => … p …` reads `s` again for every
side asked about. `decide_picture` first unfolds every definition in the goal that reads a
picture (that mentions `Picture.lines`, maybe through other definitions), replaces every
`Picture.lines "…"` by the list of lists of characters it computes to (the kernel checks this
by evaluating each picture once, through `Picture.lines_eq` to avoid decoding the string), and
then runs `decide +kernel`.
-/

open Lean Meta Elab Tactic

namespace Picture.Tactic

/-- Whether the definition of `c` mentions `Picture.lines`, maybe through other definitions. -/
partial def readsPicture (c : Name) : StateT (Std.HashMap Name Bool) MetaM Bool := do
  if c == ``Picture.lines then return true
  if let some b := (← getThe (Std.HashMap Name Bool))[c]? then return b
  modify (·.insert c false)
  let some (.defnInfo info) := (← getEnv).find? c | return false
  let mut r := false
  for d in info.value.getUsedConstants do
    if ← readsPicture d then r := true; break
  modify (·.insert c r)
  return r

/-- The string of a literal, maybe under metadata. -/
def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

/-- Unfold the picture readers of `e`, so that `Picture.lines` shows (a challenge `spec` shows
`Spec.ofString`, which shows `Picture.lines`). -/
def unfoldReaders (e : Expr) : MetaM Expr := do
  let mut e := e
  for _ in [0:8] do
    let (fl, _) ← (e.getUsedConstants.mapM fun c => do return (c, ← readsPicture c)).run {}
    let todo := fl.filterMap fun (c, b) => if b && c != ``Picture.lines then some c else none
    if todo.isEmpty then break
    e ← deltaExpand e (todo.contains ·)
  return e

/-- The strings `s` of the subterms `Picture.lines s` of `e` that are literals. -/
def pictureStrings (e : Expr) : Array String :=
  Id.run do
    let mut out : Array String := #[]
    for x in collect e do
      if !out.contains x then out := out.push x
    return out
where
  collect (e : Expr) : Array String :=
    let r : Array String :=
      if e.isAppOfArity ``Picture.lines 1 then (strLit? e.appArg!).toArray else #[]
    match e with
    | .app f a => r ++ collect f ++ collect a
    | .lam _ t b _ | .forallE _ t b _ => collect t ++ collect b
    | .letE _ t v b _ => collect t ++ collect v ++ collect b
    | .mdata _ b => collect b
    | .proj _ _ b => collect b
    | _ => r

/-- Decide a goal about puzzles and answers drawn as pictures (see the module doc). -/
elab "decide_picture" : tactic =>
  -- The lists of characters are deep terms.
  withTheReader Core.Context (fun c => { c with maxRecDepth := 1000000 }) do
  let g ← getMainGoal
  let t ← unfoldReaders (← instantiateMVars (← g.getType))
  -- The unfolded goal is the same by definition: only definitions were unfolded.
  let mut g ← g.replaceTargetDefEq t
  -- Replace every picture by its lines, proved equal by evaluation (`decide`).
  for s in pictureStrings t do
    let lhs := mkApp (mkConst ``Picture.lines) (mkStrLit s)
    -- A constant, not the list itself: the kernel then works with a small term.
    let ty ← inferType lhs
    let rhs ← mkAuxDefinition (← Term.mkAuxName `picture) ty (toExpr (Picture.lines s))
      (compile := false)
    -- `lines s = rhs` by `Picture.lines_eq`: `s = String.ofList l` by `rfl`, and
    -- `scan l none = rhs` by evaluation (`decide`).
    let l := toExpr s.toList
    let scanL := mkApp2 (mkConst ``Picture.scan) l (mkApp (mkConst ``Option.none [0])
      (mkApp (mkConst ``List [0]) (mkConst ``Char)))
    let eq ← mkEq scanL rhs
    let inst ← synthInstance (mkApp (mkConst ``Decidable) eq)
    let hp := mkApp3 (mkConst ``of_decide_eq_true) eq inst (mkApp2 (mkConst ``Eq.refl [1])
      (mkConst ``Bool) (mkConst ``Bool.true))
    let hs := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) (mkStrLit s)
    let h := mkApp5 (mkConst ``Picture.lines_eq) (mkStrLit s) l rhs hs hp
    let tgt ← instantiateMVars (← g.getType)
    -- Syntactic: `kabstract` would compare pictures with `isDefEq`, which evaluates them.
    let motive ← withLocalDeclD `x ty fun x => do
      mkLambdaFVars #[x] (tgt.replace fun y =>
        if y.isAppOfArity ``Picture.lines 1 && strLit? y.appArg! == some s then some x
        else none)
    let tgt' := motive.beta #[rhs]
    let g' ← mkFreshExprSyntheticOpaqueMVar tgt'
    -- `tgt = tgt'`, by `congrArg motive h`, then `Eq.mpr`.
    let heq := mkApp6 (mkConst ``congrArg [1, 1]) ty (mkSort 0) lhs rhs motive h
    g.assign (mkApp4 (mkConst ``Eq.mpr [0]) tgt tgt' heq g')
    g := g'.mvarId!
  replaceMainGoal [g]
  evalTactic (← `(tactic| decide +kernel))

end Picture.Tactic
