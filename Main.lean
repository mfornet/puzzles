import «Puzzles»

open Lean

def usage : String :=
  "usage:\n" ++
  "  lake exe puzzles verify FILE.json   check a proof from the web app with the kernel\n" ++
  "  lake exe puzzles check FILE.json    the same checks as compiled code only (fast)\n" ++
  "  lake exe puzzles [solve|refine] <81-char sudoku>\n" ++
  "    solve   run the full search (default)\n" ++
  "    refine  run only the heuristic: prints an outcome or a refined board\n" ++
  "    `1`-`9` are clues, `.` or `0` is empty"

/-- What a document claims, in words. -/
def describe (doc : Proof.Json.Doc) (b : Proof.Json.Built) : String :=
  let grids := (doc.claim?.map (·.2)).getD #[]
  let title := if doc.name.isEmpty then "" else s!" ({doc.name})"
  s!"{doc.game} {doc.rows}×{doc.cols}{title}:\n{b.puzzle}\n\n{b.summary}" ++
    String.join (grids.toList.map ("\n" ++ ·))

/-- `check`: compiled checks only. `verify`: build the answer term and have the kernel check it,
in the environment of `Puzzles`. -/
def checkFile (kernel : Bool) (path : String) : IO UInt32 := do
  let doc ← Proof.Json.readDoc path
  let b ← match Proof.Json.build doc with
    | .ok b => pure b
    | .error e => IO.eprintln s!"{path}: rejected: {Proof.Json.shortPath e}"; return 1
  if kernel then
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `Puzzles }] {}
    let ctx : Core.Context := { fileName := path, fileMap := default, maxHeartbeats := 0 }
    let t0 ← IO.monoMsNow
    let act : CoreM (Array Name) := do
      Proof.Json.addAnswer `answer b
      return (← collectAxioms `answer).filter (!Puzzles.Check.allowedAxioms.contains ·)
    match ← (act.toIO ctx { env }).toBaseIO with
    | .ok (bad, _) =>
      unless bad.isEmpty do
        IO.eprintln s!"{path}: rejected: depends on axioms {bad.toList}"; return 1
      IO.println s!"{path}: accepted, checked by the kernel in {(← IO.monoMsNow) - t0} ms"
    | .error e =>
      let msg := (toString e |>.splitOn "\n").headD ""
      IO.eprintln s!"{path}: rejected by the kernel: {msg}"; return 1
  else
    IO.println s!"{path}: accepted by the compiled checks (not the kernel)"
  IO.println (describe doc b)
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify", f] => checkFile true f
  | ["check", f] => checkFile false f
  | [s] | ["solve", s] | ["refine", s] =>
    if s.length != 81 then
      IO.eprintln s!"expected 81 characters, got {s.length}"
      return 1
    IO.println (if args.head? == some "refine" then Sudoku.refineString s else Sudoku.solveString s)
    return 0
  | _ => IO.eprintln usage; return 1
