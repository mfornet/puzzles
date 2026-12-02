import «Puzzles»

/-- Usage: `lake exe puzzles <81-char sudoku>` (`1`-`9` clues, `.` or `0` empty). -/
def main (args : List String) : IO Unit := do
  match args with
  | [s] =>
    if s.length != 81 then
      IO.eprintln s!"expected 81 characters, got {s.length}"
    else
      IO.println (Sudoku.solveString s)
  | _ => IO.eprintln "usage: lake exe puzzles <81-char sudoku>"
