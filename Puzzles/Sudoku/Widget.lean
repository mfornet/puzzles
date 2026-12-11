import Puzzles.Lookahead.Widget
import Puzzles.Sudoku.Tactics

/-!
# A panel showing the sudoku being solved

When the main goal is a sudoku lookahead goal, the InfoView shows the board of marks, with
columns labelled `a`–`i` and rows `1`–`9` (as `lookahead` names cells, e.g. `b3`):

* unknown: faded digit;
* on: bold;
* off: blank;
* decided cell (one digit on, all others off): big digit.

The panel is shown in every file that imports this one; it is empty on other goals.
-/

open Lean Meta Server ProofWidgets Jsx Lookahead.Widget

namespace Sudoku.Widget

/-- Cell number `k` (row-major), from the marks encoded by `Marks.encode`. -/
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

/-- The board of marks `on`, `off`, with thick lines around boxes. -/
def boardHtml (_ : Expr) (on off : Nat) : MetaM ProofWidgets.Html := do
  let marks := (Sudoku.Marks.ofBits on off).encode
  let cell (r x : Nat) : ProofWidgets.Html :=
    let st := style [("width", "2.6em"), ("height", "2.6em"), ("textAlign", "center"),
      ("verticalAlign", "middle"), ("padding", "1px"),
      ("borderTop", if r % 3 == 0 then "2px solid" else "1px solid #888"),
      ("borderLeft", if x % 3 == 0 then "2px solid" else "1px solid #888"),
      ("borderRight", if x == 8 then "2px solid" else "1px solid #888"),
      ("borderBottom", if r == 8 then "2px solid" else "1px solid #888")]
    jsx%{<td style={st}>{cellHtml marks (r * 9 + x)}</td>}
  let header := jsx%{<tr>{...#[blank] ++ (List.range 9).toArray.map colLabel}</tr>}
  let rows := (List.range 9).toArray.map fun r =>
    jsx%{<tr>{...#[rowLabel r] ++ (List.range 9).toArray.map (cell r)}</tr>}
  return jsx%{<table style={style [("borderCollapse", "collapse")]}>
    <tbody>{...#[header] ++ rows}</tbody></table>}

@[server_rpc_method]
def Panel.rpc (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) :=
  panel Sudoku.Tactic.game boardHtml props

@[widget_module]
def Panel : Component PanelWidgetProps := mk_rpc_widget% Panel.rpc

end Sudoku.Widget

show_panel_widgets [Sudoku.Widget.Panel]
