import Puzzles.Lookahead.Tactic
import ProofWidgets.Component.Panel.Basic
import ProofWidgets.Component.OfRpcMethod
import ProofWidgets.Component.HtmlDisplay

/-!
# Board panels, for any game

Helpers for a game's InfoView panel: `panel` shows the board while the main goal is one of the
game's lookahead goals, and nothing otherwise. A game declares its panel as

    @[server_rpc_method]
    def Panel.rpc (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) :=
      Lookahead.Widget.panel game boardHtml props

    @[widget_module]
    def Panel : Component PanelWidgetProps := mk_rpc_widget% Panel.rpc

    show_panel_widgets [Panel]
-/

open Lean Meta Server ProofWidgets Jsx

namespace Lookahead.Widget

/-- A CSS style object. -/
def style (kvs : List (String × String)) : Json :=
  Json.mkObj (kvs.map fun (k, v) => (k, Json.str v))

/-- The style of the row and column labels. -/
def labelStyle : Json := style [("textAlign", "center"), ("opacity", "0.6"), ("padding", "0 4px")]

/-- The label of column `x`, as `Lookahead.Tactic.parseCell` reads it: `a`, `b`, … -/
def colLabel (x : Nat) : ProofWidgets.Html :=
  jsx%{<td style={labelStyle}>{.text (String.singleton (Char.ofNat ('a'.toNat + x)))}</td>}

/-- The label of row `r` (from 0), as `Lookahead.Tactic.parseCell` reads it: `1`, `2`, … -/
def rowLabel (r : Nat) : ProofWidgets.Html := jsx%{<td style={labelStyle}>{.text s!"{r + 1}"}</td>}

/-- An empty table cell. -/
def blank : ProofWidgets.Html := jsx%{<td></td>}

/-- The panel: `html R on off` while the main goal is a lookahead goal of `g`. -/
def panel (g : Lookahead.Tactic.Game) (html : Expr → Nat → Nat → MetaM ProofWidgets.Html)
    (props : PanelWidgetProps) : RequestM (RequestTask ProofWidgets.Html) :=
  RequestM.asTask do
    let some goal := props.goals[0]? | return jsx%{<span></span>}
    goal.ctx.val.runMetaM {} do
      match ← g.goal? (← goal.mvarId.getType) with
      | some gl => html gl.rules gl.on gl.off
      | none => return jsx%{<span></span>}

end Lookahead.Widget
