import Lean
import Puzzles.Check
import Puzzles.Sudoku.Proof
import Puzzles.Binairo.Proof

/-!
# Checking proofs exported by the web app

    #check_proof "Tests/Proofs/S006.proof.json"
    #check_proof "my-puzzle.proof.json" as answer

reads a proof document (`docs/web-plan.md`, JSON `version: 1`): the puzzle, the claim (`empty`,
`unique` or `multiple`, with its grids) and the proof tree. It

1. shows the puzzle and the claim, so you can see what is proved;
2. builds the answer `{ claim := …, holds := … } : Answer (puzzle)` as a term, with the puzzle
   written as in a challenge file (`Sudoku.puzzle (.ofString "…")`,
   `Binairo.puzzle (.ofString "…")`) and every hypothesis of the game's soundness theorem
   (`Sudoku.Proof.unique`, …) proved by `Eq.refl`, so the kernel evaluates the checks;
3. adds it as a definition (named `answer` with `as answer`), which only the kernel checks;
4. runs the checks of `#check_answer`: no axioms but the standard ones, and a literal claim.

A bug here can make a good proof fail, never a bad one pass: the kernel checks the term
against the statement built from the puzzle in the file. Before calling the kernel, the same
checks run as compiled code (`build`), to point at the first bad node of the tree.

`lake exe puzzles verify FILE` does the same from the command line, and `lake exe puzzles check
FILE` runs only the compiled checks.
-/

open Lean Elab Command Meta

namespace Proof.Json

/-- A proof document, as the web app exports it. -/
structure Doc where
  game : String
  rows : Nat
  cols : Nat
  spec : String
  name : String
  claim? : Option (String × Array String)
  tree? : Option Json

def Doc.parse (j : Json) : Except String Doc := do
  let v ← j.getObjValAs? Nat "version"
  unless v == 1 do throw s!"unsupported version {v}"
  let p ← j.getObjVal? "puzzle"
  let name := ((p.getObjVal? "meta").bind (·.getObjValAs? String "name")).toOption.getD ""
  let claim? ← match j.getObjVal? "claim" with
    | .ok c => pure (some (← c.getObjValAs? String "kind", ← c.getObjValAs? (Array String) "grids"))
    | .error _ => pure none
  return { game := ← p.getObjValAs? String "game", rows := ← p.getObjValAs? Nat "rows",
           cols := ← p.getObjValAs? Nat "cols", spec := ← p.getObjValAs? String "spec", name,
           claim?, tree? := (j.getObjVal? "tree").toOption }

/-- Read a tree. `item` turns coordinates into a bit, `rule` reads a rule of the game. -/
partial def parseTree {C : Type} (item : Array Nat → Except String Nat)
    (rule : String → Array Nat → Except String C) (j : Json) (path : String) :
    Except String (Tree C) := do
  let at_ {α} (x : Except String α) : Except String α := x.mapError (s!"{path}: " ++ ·)
  if let .ok c := j.getObjVal? "split" then
    let n ← at_ (item (← at_ (fromJson? c)))
    let on ← parseTree item rule (← at_ (j.getObjVal? "on")) (path ++ ".on")
    let off ← parseTree item rule (← at_ (j.getObjVal? "off")) (path ++ ".off")
    return .split n on off
  if let .ok c := j.getObjVal? "contra" then
    let name ← at_ (c.getObjValAs? String "rule")
    let args ← at_ (c.getObjValAs? (Array Nat) "args")
    if name == "overlap" then return .overlap (← at_ (item args))
    return .contra (← at_ (rule name args))
  if (j.getObjVal? "solved").isOk then return .solved
  if (j.getObjVal? "open").isOk then return .todo
  throw s!"{path}: not a proof node: {j.compress.take 80}"

/-- The tree as a term. -/
partial def treeExpr {C : Type} (C' : Expr) (rule : C → Expr) : Tree C → Expr
  | .split n a b => mkApp4 (mkConst ``Proof.Tree.split) C' (mkRawNatLit n) (treeExpr C' rule a)
      (treeExpr C' rule b)
  | .overlap n => mkApp2 (mkConst ``Proof.Tree.overlap) C' (mkRawNatLit n)
  | .contra r => mkApp2 (mkConst ``Proof.Tree.contra) C' (rule r)
  | .solved => mkApp (mkConst ``Proof.Tree.solved) C'
  | .todo => mkApp (mkConst ``Proof.Tree.todo) C'

/-- The first node where `Tree.check` fails, as a path from the root. -/
partial def firstFail {I C : Type} {R : Lookahead.Rules I} [Repr C] (K : Checker R C)
    (fin : Nat → Nat → Bool) : Tree C → Nat × Nat → String → Option String
  | .split n a b, s, p => match K.item n with
    | some i => firstFail K fin a (R.set i true s) (p ++ ".on") <|>
        firstFail K fin b (R.set i false s) (p ++ ".off")
    | none => some s!"{p}: no item with bit {n}"
  | .overlap n, s, p =>
    if Tree.check K fin (.overlap n) s then none else some s!"{p}: no overlap at bit {n}"
  | .contra r, s, p =>
    if K.rule r s.1 s.2 then none else some s!"{p}: the rule {reprStr r} is not broken here"
  | .solved, s, p =>
    if fin s.1 s.2 then none else some s!"{p}: the marks here are not the claimed solution"
  | .todo, _, p => some s!"{p}: an open leaf (only a draft or a proof of `multiple` has them)"

/-- A path with runs of the same branch counted: `tree.on.on.on.off` is `tree.on×3.off`. -/
def shortPath (msg : String) : String :=
  let (path, rest) := match msg.splitOn ": " with
    | p :: r => (p, ": ".intercalate r)
    | [] => ("", "")
  if !path.startsWith "tree" then msg else
  let parts := (path.splitOn ".").drop 1
  let runs := parts.foldl (fun (acc : List (String × Nat)) p => match acc with
    | (q, k) :: t => if q == p then (q, k + 1) :: t else (p, 1) :: (q, k) :: t
    | [] => [(p, 1)]) []
  let segs := runs.reverse.map fun (p, k) => if k == 1 then p else s!"{p}×{k}"
  ".".intercalate ("tree" :: segs) ++ ": " ++ rest

/-! ### Terms -/

def natE (n : Nat) : Expr := mkRawNatLit n
def reflE (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty a
def reflNat (n : Nat) : Expr := reflE (mkConst ``Nat) (natE n)
def reflTrue : Expr := reflE (mkConst ``Bool) (mkConst ``Bool.true)
def reflStr (s : String) : Expr := reflE (mkConst ``String) (mkStrLit s)
def boolE (b : Bool) : Expr := toExpr b

/-- The characters of `s` as a list literal (see `Clues.ofString_list`). -/
def charsE (s : String) : Expr :=
  let char := mkConst ``Char
  s.toList.foldr (fun c t => mkApp3 (mkConst ``List.cons [Level.zero]) char (toExpr c) t)
    (mkApp (mkConst ``List.nil [Level.zero]) char)

/-- What `build` makes of a document. -/
structure Built where
  /-- `Answer P`. -/
  type : Expr
  /-- `{ claim := …, holds := … }`. -/
  value : Expr
  claim : Expr
  /-- The literal builders of the claim, for `Puzzles.Check.checkClaim`. -/
  builders : Array Name
  kind : String
  stats : Tree.Stats
  /-- The puzzle, as text. -/
  puzzle : String

def claimOf (doc : Doc) : Except String (String × Array String) := do
  let some (kind, grids) := doc.claim?
    | throw "no claim: only a final proof can be checked (export it with \"export for Lean\")"
  let need := match kind with | "empty" => 0 | "unique" => 1 | "multiple" => 2 | _ => 3
  if need == 3 then throw s!"unknown claim kind {kind}"
  if grids.size < need then throw s!"a {kind} claim needs {need} grid(s)"
  return (kind, grids)

def treeOf {C : Type} (doc : Doc) (item : Array Nat → Except String Nat)
    (rule : String → Array Nat → Except String C) : Except String (Tree C) := do
  let some j := doc.tree? | throw "no proof tree"
  parseTree item rule j "tree"

def bitFor (bound : Nat) (n : Nat) (what : String) : Except String Nat :=
  if n < bound then pure n else throw s!"{what} out of range"

/-! ### Sudoku -/

namespace Sudoku
open _root_.Sudoku _root_.Sudoku.Proof

def item (a : Array Nat) : Except String Nat := do
  let #[r, x, d] := a | throw s!"a sudoku item is [row, column, digit], got {a}"
  unless r < 9 && x < 9 && 1 ≤ d && d ≤ 9 do throw s!"no sudoku item {a}"
  return (r * 9 + x) * 9 + (d - 1)

def rule (name : String) (a : Array Nat) : Except String Rule := do
  let d (k : Nat) := a[k]! - 1
  match name, a.size with
  | "noDigit", 2 => pure (.noDigit a[0]! a[1]!)
  | "rowMissing", 2 => pure (.rowMissing a[0]! (d 1))
  | "colMissing", 2 => pure (.colMissing a[0]! (d 1))
  | "boxMissing", 2 => pure (.boxMissing a[0]! (d 1))
  | "peersClash", 5 => pure (.peersClash a[0]! a[1]! a[2]! a[3]! (d 4))
  | _, _ => throw s!"unknown sudoku rule {name} {a}"

def ruleE : Rule → Expr
  | .noDigit r x => mkApp2 (mkConst ``Rule.noDigit) (natE r) (natE x)
  | .rowMissing r d => mkApp2 (mkConst ``Rule.rowMissing) (natE r) (natE d)
  | .colMissing x d => mkApp2 (mkConst ``Rule.colMissing) (natE x) (natE d)
  | .boxMissing b d => mkApp2 (mkConst ``Rule.boxMissing) (natE b) (natE d)
  | .peersClash a b c e d =>
    mkAppN (mkConst ``Rule.peersClash) #[natE a, natE b, natE c, natE e, natE d]

/-- A full grid: its number, the bitmask of its items, and the arguments `s l hs n hn on hon hv`
of `Sudoku.Proof.unique`. -/
def grid (pre : Bool) (nc : Nat) (s : String) : Except String (Nat × Array Expr) := do
  unless s.length == 81 && s.all (fun c => '1' ≤ c && c ≤ '9') do
    throw s!"a sudoku grid is 81 digits 1-9, got {s}"
  let n := Clues.listNat s.toList
  let on := mask (gridItems (gridOfNat n))
  unless !pre || validBits nc n on do throw s!"the grid {s} is not a solution of the puzzle"
  return (n, #[mkStrLit s, charsE s, reflStr s, natE n, reflNat n, natE on, reflNat on, reflTrue])

def build (pre : Bool) (doc : Doc) : Except String Built := do
  unless doc.rows == 9 && doc.cols == 9 && doc.spec.length == 81 do
    throw "a sudoku is 9×9, with 81 characters of clues"
  let (kind, grids) ← claimOf doc
  let nc := Clues.listNat doc.spec.toList
  let c := Clues.ofNat nc
  let cE := mkApp (mkConst ``Clues.ofString) (mkStrLit doc.spec)
  let hcn := mkAppN (mkConst ``Clues.ofString_list)
    #[mkStrLit doc.spec, charsE doc.spec, natE nc, reflStr doc.spec, reflNat nc]
  let P := mkApp (mkConst ``puzzle) cE
  let gridE (s : String) := mkApp (mkConst ``_root_.Sudoku.grid) (mkStrLit s)
  let R := rules c
  let K := checker c
  let C := mkConst ``Rule
  let base := #[cE, natE nc, hcn]
  let puzzleText := "\n".intercalate <| (List.range 9).map fun r =>
    String.ofList ((doc.spec.toList.drop (9 * r)).take 9)
  let (claim, holds, stats) ← match kind with
    | "empty" =>
      let t ← treeOf doc item rule
      if pre then
        if let some e := firstFail K (fun _ _ => false) t (_root_.Proof.start R) "tree" then throw e
      pure (mkApp (mkConst ``Claim.none) P,
        mkAppN (mkConst ``Sudoku.Proof.none) (base ++ #[treeExpr C ruleE t, reflTrue]), t.stats)
    | "unique" =>
      let (n, g) ← grid pre nc grids[0]!
      let t ← treeOf doc item rule
      let fin := _root_.Proof.solvedAt (R := R) (oneHotGrid (gridOfNat n))
      if pre then
        if let some e := firstFail K fin t (_root_.Proof.start R) "tree" then throw e
      pure (mkApp2 (mkConst ``Claim.unique) P (gridE grids[0]!),
        mkAppN (mkConst ``Sudoku.Proof.unique) (base ++ g ++ #[treeExpr C ruleE t, reflTrue]),
        t.stats)
    | _ =>
      let (n₁, g₁) ← grid pre nc grids[0]!
      let (n₂, g₂) ← grid pre nc grids[1]!
      unless !pre || differ n₁ n₂ do throw "the two grids of a multiple claim must differ"
      let stats := ((doc.tree?.map fun j => (parseTree item rule j "tree").toOption.map
        Tree.stats).join).getD {}
      pure (mkApp3 (mkConst ``Claim.multiple) P (gridE grids[0]!) (gridE grids[1]!),
        mkAppN (mkConst ``Sudoku.Proof.multiple) (base ++ g₁ ++ g₂ ++ #[reflTrue]), stats)
  return { type := mkApp (mkConst ``Answer) P, value := mkApp3 (mkConst ``Answer.mk) P claim holds,
           claim, builders := #[``_root_.Sudoku.grid], kind, stats, puzzle := puzzleText }

end Sudoku

/-! ### Binairo+ -/

namespace Binairo
open _root_.Binairo _root_.Binairo.Proof

def item (rows cols : Nat) (a : Array Nat) : Except String Nat := do
  let #[r, c] := a | throw s!"a binairo item is [row, column], got {a}"
  unless r < rows && c < cols do throw s!"no cell {a}"
  return r * cols + c

def rule (name : String) (a : Array Nat) : Except String Rule := do
  let b (k : Nat) := a[k]! == 1
  match name, a.size with
  | "right", 5 => pure (.right a[0]! a[1]! (b 2) (b 3) (b 4))
  | "down", 5 => pure (.down a[0]! a[1]! (b 2) (b 3) (b 4))
  | "threeRow", 3 => pure (.threeRow a[0]! a[1]! (b 2))
  | "threeCol", 3 => pure (.threeCol a[0]! a[1]! (b 2))
  | "rowExcess", 2 => pure (.rowExcess a[0]! (b 1))
  | "colExcess", 2 => pure (.colExcess a[0]! (b 1))
  | _, _ => throw s!"unknown binairo rule {name} {a}"

def ruleE : Rule → Expr
  | .right r c v x y =>
    mkAppN (mkConst ``Rule.right) #[natE r, natE c, boolE v, boolE x, boolE y]
  | .down r c v x y => mkAppN (mkConst ``Rule.down) #[natE r, natE c, boolE v, boolE x, boolE y]
  | .threeRow r c v => mkApp3 (mkConst ``Rule.threeRow) (natE r) (natE c) (boolE v)
  | .threeCol r c v => mkApp3 (mkConst ``Rule.threeCol) (natE r) (natE c) (boolE v)
  | .rowExcess r v => mkApp2 (mkConst ``Rule.rowExcess) (natE r) (boolE v)
  | .colExcess c v => mkApp2 (mkConst ``Rule.colExcess) (natE c) (boolE v)

def packedE (p : Packed) : Expr :=
  mkAppN (mkConst ``Packed.mk)
    #[natE p.black, natE p.white, natE p.sameRight, natE p.diffRight, natE p.sameDown, natE p.diffDown]

def build (pre : Bool) (doc : Doc) : Except String Built := do
  let rows := doc.rows
  let cols := doc.cols
  unless 0 < rows && 0 < cols do throw "the board is empty"
  let (kind, grids) ← claimOf doc
  let p := Packed.ofList rows cols doc.spec.toList
  let s : Spec rows cols := Spec.ofPacked p
  let rE := mkNatLit rows
  let cE := mkNatLit cols
  let pE := packedE p
  let sE := mkApp3 (mkConst ``Spec.ofString) rE cE (mkStrLit doc.spec)
  let hp := mkAppN (mkConst ``Spec.ofString_eq)
    #[rE, cE, mkStrLit doc.spec, charsE doc.spec, pE, reflStr doc.spec, reflE (mkConst ``Packed) pE]
  let P := mkApp3 (mkConst ``puzzle) rE cE sE
  let gridE (str : String) := mkApp3 (mkConst ``_root_.Binairo.grid) rE cE (mkStrLit str)
  let grid (str : String) : Except String (Nat × Array Expr) := do
    unless str.length == rows * cols && str.all (fun c => c == '0' || c == '1') do
      throw s!"a binairo grid is {rows * cols} characters 0 or 1, got {str}"
    let n := _root_.Packed.bits (· == '1') str.toList
    unless !pre || decide (Valid s (gridOfNat n)) do throw s!"the grid {str} is not a solution of the puzzle"
    return (n, #[mkStrLit str, charsE str, reflStr str, natE n, reflNat n, reflTrue])
  let R := rules s
  let K := checker s
  let C := mkConst ``Rule
  let base := #[rE, cE, sE, pE, hp]
  let (claim, holds, stats) ← match kind with
    | "empty" =>
      let t ← treeOf doc (item rows cols) rule
      if pre then
        if let some e := firstFail K (fun _ _ => false) t (_root_.Proof.start R) "tree" then throw e
      pure (mkApp (mkConst ``Claim.none) P,
        mkAppN (mkConst ``Binairo.Proof.none) (base ++ #[treeExpr C ruleE t, reflTrue]), t.stats)
    | "unique" =>
      let (n, g) ← grid grids[0]!
      let t ← treeOf doc (item rows cols) rule
      let fin := _root_.Proof.solvedAt (R := R) (gridOfNat n)
      if pre then
        if let some e := firstFail K fin t (_root_.Proof.start R) "tree" then throw e
      pure (mkApp2 (mkConst ``Claim.unique) P (gridE grids[0]!),
        mkAppN (mkConst ``Binairo.Proof.unique) (base ++ g ++ #[treeExpr C ruleE t, reflTrue]),
        t.stats)
    | _ =>
      let (n₁, g₁) ← grid grids[0]!
      let (n₂, g₂) ← grid grids[1]!
      unless !pre || differ (rows := rows) (cols := cols) n₁ n₂ do
        throw "the two grids of a multiple claim must differ"
      let stats := ((doc.tree?.map fun j => (parseTree (item rows cols) rule j "tree").toOption.map
        Tree.stats).join).getD {}
      pure (mkApp3 (mkConst ``Claim.multiple) P (gridE grids[0]!) (gridE grids[1]!),
        mkAppN (mkConst ``Binairo.Proof.multiple) (base ++ g₁ ++ g₂ ++ #[reflTrue]), stats)
  return { type := mkApp (mkConst ``Answer) P, value := mkApp3 (mkConst ``Answer.mk) P claim holds,
           claim, builders := #[``_root_.Binairo.grid], kind, stats,
           puzzle := "\n".intercalate ((doc.spec.splitOn "\n").filter (fun l => !l.all Char.isWhitespace)) }

end Binairo

/-- Read a document and build its answer term, running every check as compiled code first. -/
def build (doc : Doc) (pre := true) : Except String Built :=
  match doc.game with
  | "sudoku" => Sudoku.build pre doc
  | "binairo" => Binairo.build pre doc
  | g => throw s!"unknown game {g}"

def readDoc (path : System.FilePath) : IO Doc := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= Doc.parse with
  | .ok d => pure d
  | .error e => throw <| IO.userError s!"{path}: {e}"

/-- One line about the tree. -/
def Built.summary (b : Built) : String :=
  let s := b.stats
  s!"{b.kind} · {s.splits} splits, {s.contra} contradictions, {s.solved} solved, depth {s.depth}"

/-- Add the answer as definition `name`, which the kernel checks. -/
def addAnswer (name : Name) (b : Built) : CoreM Unit :=
  -- Check now, not in a background task, so that errors and timings belong to this command.
  withOptions (Elab.async.set · false) do
    let d : DefinitionVal := {
      name := name, levelParams := [], type := b.type, value := b.value,
      hints := ReducibilityHints.opaque, safety := .safe }
    addDecl (.defnDecl d)

/-! ### The command -/

/-- `#check_proof "file.json"` checks a proof exported by the web app (see the module doc).
`#check_proof "file.json" as answer` names the checked answer `answer`, and
`#check_proof "file.json" : Challenge as answer` also gives it the type `Challenge` (which must
be the same puzzle), so that `#check_answer answer : Challenge using …` accepts it. A relative
path is read from the folder of the current file, then from the working directory. -/
syntax (name := checkProofCmd) "#check_proof " str (" : " ident)? (" as " ident)? : command

/-- Skip the compiled checks of `#check_proof` and leave every check to the kernel (for testing
that the kernel rejects a bad proof on its own). -/
register_option proof.precheck : Bool := {
  defValue := true
  descr := "#check_proof: run the checks as compiled code before the kernel does"
}

/-- The puzzle of a challenge type `Answer (Sudoku.puzzle x)` or `Answer (Binairo.puzzle x)`,
with `x` a definition `.ofString "…"`: game, rows, columns and spec. -/
def challengePuzzle? (ty : Expr) : MetaM (Option (String × Nat × Nat × String)) := do
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Answer 1 do return none
  let p := ty.appArg!.consumeMData
  let (game, rows, cols) ← match p.getAppFn.constName?, p.getAppArgs with
    | some ``_root_.Sudoku.puzzle, #[_] => pure ("sudoku", some 9, some 9)
    | some ``_root_.Binairo.puzzle, #[r, c, _] => pure ("binairo", ← evalNat r, ← evalNat c)
    | _, _ => return none
  let (some rows, some cols) := (rows, cols) | return none
  let mut x := p.appArg!.consumeMData
  if let some n := x.constName? then
    let some v := (← getConstInfo n).value? | return none
    x := v.consumeMData
  let .lit (.strVal spec) := x.appArg!.consumeMData | return none
  return some (game, rows, cols, spec)

def resolvePath (file : String) : CommandElabM System.FilePath := do
  let p : System.FilePath := file
  if p.isAbsolute then return p
  if let some dir := (System.FilePath.mk (← getFileName)).parent then
    if ← (dir / p).pathExists then return dir / p
  return p

elab_rules : command
  | `(#check_proof $file:str $[: $chal?]? $[as $id?]?) => do
    let path ← resolvePath file.getString
    let doc ← readDoc path
    -- With a challenge, the puzzle must be the challenge's; it is then written with the
    -- challenge's own string, so that the kernel compares the types at once.
    let (doc, ty?) ← match chal? with
      | none => pure (doc, none)
      | some chal => liftTermElabM do
        let c ← realizeGlobalConstNoOverloadWithInfo chal
        let some (game, rows, cols, spec) ← challengePuzzle? (mkConst c)
          | throwError "`{c}` is not a challenge written `Answer (Sudoku.puzzle x)` or \
              `Answer (Binairo.puzzle x)`, with `x` defined as `.ofString \"…\"`"
        let same := game == doc.game && rows == doc.rows && cols == doc.cols &&
          if game == "sudoku" then
            _root_.Sudoku.Clues.listNat spec.toList == _root_.Sudoku.Clues.listNat doc.spec.toList
          else
            _root_.Binairo.Packed.ofList rows cols spec.toList ==
              _root_.Binairo.Packed.ofList rows cols doc.spec.toList
        unless same do throwError "{path}: the proof is about another puzzle than `{c}`"
        pure ({ doc with spec }, some (mkConst c))
    let b ← match build doc (proof.precheck.get (← getOptions)) with
      | .ok b => pure b
      | .error e => throwError "{path}: rejected: {shortPath e}"
    -- The kernel checks again that the types agree.
    let b := match ty? with | some ty => { b with type := ty } | none => b
    let name ← match id? with
      | some id => pure ((← getCurrNamespace) ++ id.getId)
      | none =>
        let base := Name.mkSimple "checkedProof"
        let env ← getEnv
        let mut n := base
        let mut k := 1
        while env.contains n do
          n := base.appendIndexAfter k
          k := k + 1
        pure n
    let t0 ← IO.monoMsNow
    try liftCoreM <| addAnswer name b
    catch e =>
      -- The kernel's message prints the whole term: keep its first line.
      let msg := ((← e.toMessageData.toString).splitOn "\n").headD ""
      throwError "{path}: rejected by the kernel: {msg}"
    let ms := (← IO.monoMsNow) - t0
    liftTermElabM do
      let bad := (← collectAxioms name).filter (!Puzzles.Check.allowedAxioms.contains ·)
      unless bad.isEmpty do throwError "the answer depends on axioms that are not allowed: {bad.toList}"
      Puzzles.Check.checkClaim b.builders b.claim
      let desc ← Puzzles.Check.evalString (← mkAppM ``Claim.describe #[b.claim])
      let title := if doc.name.isEmpty then "" else s!" ({doc.name})"
      logInfo m!"{path}{title}: accepted as `{name}`, checked by the kernel in {ms} ms\n\
        {doc.game} {doc.rows}×{doc.cols}:\n{b.puzzle}\n\n{b.summary}\n{desc}"

end Proof.Json
