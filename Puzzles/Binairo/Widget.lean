import Puzzles.Lookahead.Widget
import Puzzles.Binairo.Tactics

/-!
# A panel showing the Binairo+ being solved

When the main goal is a binairo lookahead goal, the InfoView shows the board, with columns
labelled `a`, `b`, … and rows `1`, `2`, … (as `lookahead` names cells, e.g. `b3`): black and
white circles for the marked cells, a faint dot for unknown cells, a red `!` for a cell marked
both colors, and the `=` and `×` signs between cells.

The panel is shown in every file that imports this one; it is empty on other goals.
-/

open Lean Meta Server ProofWidgets Jsx Lookahead.Widget

namespace Binairo.Widget

/-- A circle of the given fill. -/
def circle (fill : String) : ProofWidgets.Html :=
  let st := style [("display", "inline-block"), ("width", "1.5em"), ("height", "1.5em"),
    ("borderRadius", "50%"), ("border", "2px solid #444"), ("background", fill),
    ("boxSizing", "border-box")]
  jsx%{<span style={st}></span>}

/-- Cell `(r, c)` of the board `b` with marks `on`, `off`. -/
def cellHtml (b : Binairo.Tactic.Board) (on off r c : Nat) : ProofWidgets.Html :=
  let content : ProofWidgets.Html :=
    if on.testBit (b.bit r c) && off.testBit (b.bit r c) then
      jsx%{<span style={style [("color", "red"), ("fontWeight", "bold")]}>!</span>}
    else match b.color on off r c with
      | some true => circle "#222"
      | some false => circle "#fff"
      | none => jsx%{<span style={style [("opacity", "0.4")]}>·</span>}
  let st := style [("width", "2.2em"), ("height", "2.2em"), ("textAlign", "center"),
    ("verticalAlign", "middle"), ("border", "1px solid #888")]
  jsx%{<td style={st}>{content}</td>}

/-- A sign between two cells: `=`, `×`, or nothing. -/
def signHtml (v : Option Bool) : ProofWidgets.Html :=
  let txt := match v with | some true => "=" | some false => "×" | none => ""
  let st := style [("textAlign", "center"), ("fontWeight", "bold"), ("fontSize", "0.9em"),
    ("padding", "0"), ("width", "0.9em"), ("height", "0.9em")]
  jsx%{<td style={st}>{.text txt}</td>}

/-- The board of rules `R` with marks `on`, `off`. -/
def boardHtml (R : Expr) (on off : Nat) : MetaM ProofWidgets.Html := do
  let some b := Binairo.Tactic.readRules? R | return jsx%{<span></span>}
  let cols := (List.range b.cols).toArray
  let notLast (c : Nat) : Bool := c + 1 != b.cols
  -- Columns of the table: a label, then cells and signs alternating.
  let headerCells := #[blank] ++ cols.flatMap fun c =>
    #[colLabel c] ++ (if notLast c then #[blank] else #[])
  let header := jsx%{<tr>{...headerCells}</tr>}
  let cellRow (r : Nat) :=
    let tds := #[rowLabel r] ++ cols.flatMap fun c =>
      #[cellHtml b on off r c] ++ (if notLast c then #[signHtml (b.right r c)] else #[])
    jsx%{<tr>{...tds}</tr>}
  let signRow (r : Nat) :=
    let tds := #[blank] ++ cols.flatMap fun c =>
      #[signHtml (b.down r c)] ++ (if notLast c then #[blank] else #[])
    jsx%{<tr>{...tds}</tr>}
  let rows := (List.range b.rows).toArray.flatMap fun r =>
    #[cellRow r] ++ (if r + 1 != b.rows then #[signRow r] else #[])
  return jsx%{<table style={style [("borderCollapse", "collapse")]}>
    <tbody>{...#[header] ++ rows}</tbody></table>}

@[server_rpc_method]
def Panel.rpc (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) :=
  panel Binairo.Tactic.game boardHtml props

@[widget_module]
def Panel : Component PanelWidgetProps := mk_rpc_widget% Panel.rpc

end Binairo.Widget

show_panel_widgets [Binairo.Widget.Panel]
