import Puzzles.Check
import Puzzles.SudokuSolving
import Puzzles.SudokuTactics
import ProofWidgets.Component.Panel.Basic
import ProofWidgets.Component.OfRpcMethod
import ProofWidgets.Component.HtmlDisplay

/-!
# A panel showing the sudoku being solved

When the main goal is `Sudoku.Solving c m f` or `Sudoku.Contra c m`, the InfoView shows
the board of marks `m`, with columns labelled `a`–`i` and rows `1`–`9` (as `sudoku_lookahead`
names cells, e.g. `b3`):

* unknown: faded digit;
* on: bold;
* off: blank;
* decided cell (one digit on, all others off): big digit.

The panel is shown in every file that imports this one; it is empty on other goals.
-/

open Lean Meta Server ProofWidgets Jsx

namespace Sudoku.Widget

/-- The marks of a `Solving` or `Contra` goal, as a `Marks.encode` string. -/
def solvingMarks (ty : Expr) : MetaM (Option String) := do
  let ty ← instantiateMVars ty
  let m ← match ty.getAppFn.constName?, ty.getAppNumArgs with
    | some ``Sudoku.Solving, 3 => pure (ty.getArg! 1)
    | some ``Sudoku.Contra, 2 => pure (ty.getArg! 1)
    | _, _ => return none
  if m.hasFVar || m.hasMVar then return none
  return some (← Sudoku.Tactic.evalMarks ``Sudoku.Marks.encode Sudoku.Marks.encode m)

/-- A CSS style object. -/
def style (kvs : List (String × String)) : Json :=
  Json.mkObj (kvs.map fun (k, v) => (k, Json.str v))

/-- Cell number `k` (row-major), from the encoded marks. -/
def cellHtml (marks : String) (k : Nat) : ProofWidgets.Html :=
  let at_ (d : Nat) : Char := (marks.toList[k * 9 + d]?).getD '?'
  let ons := (List.range 9).filter fun d => at_ d == '1'
  let decided := ons.length == 1 && (List.range 9).all fun d => at_ d != '?'
  if decided then
    let st := style [("fontSize", "1.4em"), ("fontWeight", "bold")]
    jsx%{<span style={st}>{.text s!"{ons[0]! + 1}"}</span>}
  else
    let notes := (List.range 9).toArray.map fun d =>
      let (txt, st) : String × List (String × String) := match at_ d with
        | '1' => (s!"{d+1}", [("fontWeight", "bold")])
        | '0' => (" ", [])
        | _   => (s!"{d+1}", [("opacity", "0.6")])
      jsx%{<span style={style st}>{.text txt}</span>}
    let st := style [("display", "grid"), ("gridTemplateColumns", "repeat(3, 1fr)"),
                     ("fontSize", "0.7em"), ("lineHeight", "1.1")]
    jsx%{<div style={st}>{...notes}</div>}

/-- The board, with thick lines around boxes. -/
def boardHtml (marks : String) : ProofWidgets.Html :=
  let cell (r x : Nat) : ProofWidgets.Html :=
    let st := style [("width", "2.6em"), ("height", "2.6em"), ("textAlign", "center"),
      ("verticalAlign", "middle"), ("padding", "1px"),
      ("borderTop", if r % 3 == 0 then "2px solid" else "1px solid #888"),
      ("borderLeft", if x % 3 == 0 then "2px solid" else "1px solid #888"),
      ("borderRight", if x == 8 then "2px solid" else "1px solid #888"),
      ("borderBottom", if r == 8 then "2px solid" else "1px solid #888")]
    jsx%{<td style={st}>{cellHtml marks (r * 9 + x)}</td>}
  -- Labels as `sudoku_lookahead` names cells: column letter, then row number (`b3`).
  let labelSt := style [("textAlign", "center"), ("opacity", "0.6"), ("padding", "0 4px")]
  let corner := jsx%{<td></td>}
  let colLabel (x : Nat) : ProofWidgets.Html :=
    jsx%{<td style={labelSt}>{.text (String.singleton (Char.ofNat ('a'.toNat + x)))}</td>}
  let header := jsx%{<tr>{...#[corner] ++ (List.range 9).toArray.map colLabel}</tr>}
  let rows := (List.range 9).toArray.map fun r =>
    let rowLabel := jsx%{<td style={labelSt}>{.text s!"{r + 1}"}</td>}
    jsx%{<tr>{...#[rowLabel] ++ (List.range 9).toArray.map (cell r)}</tr>}
  jsx%{<table style={style [("borderCollapse", "collapse")]}>
    <tbody>{...#[header] ++ rows}</tbody></table>}

@[server_rpc_method]
def Panel.rpc (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) :=
  RequestM.asTask do
    let some g := props.goals[0]? | return jsx%{<span></span>}
    g.ctx.val.runMetaM {} do
      match ← solvingMarks (← g.mvarId.getType) with
      | some marks => return boardHtml marks
      | none => return jsx%{<span></span>}

@[widget_module]
def Panel : Component PanelWidgetProps := mk_rpc_widget% Panel.rpc

end Sudoku.Widget

show_panel_widgets [Sudoku.Widget.Panel]
