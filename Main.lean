import «Puzzles»

def usage : String :=
  "usage: lake exe puzzles [solve|refine] <81-char sudoku>\n" ++
  "  solve   run the full search (default)\n" ++
  "  refine  run only the heuristic: prints an outcome or a refined board\n" ++
  "  `1`-`9` are clues, `.` or `0` is empty"

def main (args : List String) : IO Unit := do
  let (cmd, s) ← match args with
    | [s] => pure ("solve", s)
    | [cmd, s] => pure (cmd, s)
    | _ => IO.eprintln usage; return
  if s.length != 81 then
    IO.eprintln s!"expected 81 characters, got {s.length}"
    return
  match cmd with
  | "solve" => IO.println (Sudoku.solveString s)
  | "refine" => IO.println (Sudoku.refineString s)
  | _ => IO.eprintln usage
