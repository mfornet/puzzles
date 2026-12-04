import Puzzles.Check
import Puzzles.SudokuSolving
import ProofWidgets.Component.Panel.Basic
import ProofWidgets.Component.OfRpcMethod
import ProofWidgets.Component.HtmlDisplay

/-!
# A panel showing the sudoku being solved

When the main goal is `Sudoku.Solving c m f` or `Sudoku.Contra c m`, the InfoView shows the board of marks `m`,
colored by what the last step changed:

* unknown: faded digit;
* on: bold, green if the last step turned it on;
* off: blank, or red and struck through if the last step turned it off;
* decided cell (one digit on, all others off): big digit, green if the last step decided it.

The marks before the last step are the last argument of the outermost step function
(`markCells m`, `markClues c m`, …): every step should follow this convention.

The panel is shown in every file that imports this one; it is empty on other goals.
-/

open Lean Meta Server ProofWidgets Jsx

namespace Sudoku.Widget

/-- The marks of a `Solving` or `Contra` goal and, if there was a step, the marks before it, both as
`Marks.encode` strings. -/
def solvingMarks (ty : Expr) : MetaM (Option (String × Option String)) := do
  let ty ← instantiateMVars ty
  let m ← match ty.getAppFn.constName?, ty.getAppNumArgs with
    | some ``Sudoku.Solving, 3 => pure (ty.getArg! 1)
    | some ``Sudoku.Contra, 2 => pure (ty.getArg! 1)
    | _, _ => return none
  if m.hasFVar || m.hasMVar then return none
  let enc (e : Expr) := Puzzles.Check.evalString (mkApp (mkConst ``Sudoku.Marks.encode) e)
  let prev ← if m.isApp && (← isDefEq (← inferType m.appArg!) (mkConst ``Sudoku.Marks))
    then some <$> enc m.appArg! else pure none
  return some (← enc m, prev)

/-- A CSS style object. -/
def style (kvs : List (String × String)) : Json :=
  Json.mkObj (kvs.map fun (k, v) => (k, Json.str v))

def green := "#2e7d32"
def red := "#c62828"

/-- Cell number `k` (row-major), from the encoded marks now and before the last step. -/
def cellHtml (now : String) (prev : Option String) (k : Nat) : ProofWidgets.Html :=
  let at_ (s : String) (d : Nat) : Char := (s.toList[k * 9 + d]?).getD '?'
  let before (d : Nat) : Char := match prev with | some p => at_ p d | none => '?'
  let ons := (List.range 9).filter fun d => at_ now d == '1'
  let decided := ons.length == 1 && (List.range 9).all fun d => at_ now d != '?'
  if decided then
    let fresh := (List.range 9).any fun d => at_ now d != before d
    let st := style [("fontSize", "1.4em"), ("fontWeight", "bold"),
                     ("color", if fresh then green else "inherit")]
    jsx%{<span style={st}>{.text s!"{ons[0]! + 1}"}</span>}
  else
    let notes := (List.range 9).toArray.map fun d =>
      let (txt, st) : String × List (String × String) := match at_ now d, before d with
        | '1', '1' => (s!"{d+1}", [("fontWeight", "bold")])
        | '1', _   => (s!"{d+1}", [("fontWeight", "bold"), ("color", green)])
        | '0', '0' => (" ", [])
        | '0', _   => (s!"{d+1}", [("color", red), ("textDecoration", "line-through")])
        | _, _     => (s!"{d+1}", [("opacity", "0.6")])
      jsx%{<span style={style st}>{.text txt}</span>}
    let st := style [("display", "grid"), ("gridTemplateColumns", "repeat(3, 1fr)"),
                     ("fontSize", "0.7em"), ("lineHeight", "1.1")]
    jsx%{<div style={st}>{...notes}</div>}

/-- The board, with thick lines around boxes. -/
def boardHtml (now : String) (prev : Option String) : ProofWidgets.Html :=
  let cell (r x : Nat) : ProofWidgets.Html :=
    let st := style [("width", "2.6em"), ("height", "2.6em"), ("textAlign", "center"),
      ("verticalAlign", "middle"), ("padding", "1px"),
      ("borderTop", if r % 3 == 0 then "2px solid" else "1px solid #888"),
      ("borderLeft", if x % 3 == 0 then "2px solid" else "1px solid #888"),
      ("borderRight", if x == 8 then "2px solid" else "1px solid #888"),
      ("borderBottom", if r == 8 then "2px solid" else "1px solid #888")]
    jsx%{<td style={st}>{cellHtml now prev (r * 9 + x)}</td>}
  let rows := (List.range 9).toArray.map fun r =>
    jsx%{<tr>{...(List.range 9).toArray.map (cell r)}</tr>}
  jsx%{<table style={style [("borderCollapse", "collapse")]}><tbody>{...rows}</tbody></table>}

@[server_rpc_method]
def Panel.rpc (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) :=
  RequestM.asTask do
    let some g := props.goals[0]? | return jsx%{<span></span>}
    g.ctx.val.runMetaM {} do
      match ← solvingMarks (← g.mvarId.getType) with
      | some (now, prev) => return boardHtml now prev
      | none => return jsx%{<span></span>}

@[widget_module]
def Panel : Component PanelWidgetProps := mk_rpc_widget% Panel.rpc

end Sudoku.Widget

show_panel_widgets [Sudoku.Widget.Panel]
