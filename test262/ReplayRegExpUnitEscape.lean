import ReplayBasis
import Lean.Meta.Tactic.AuxLemma
import Test262RegExpUnitEscapeCuts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpUnitEscapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpUnitEscape.lexAll body | throwError "unsupported Unicode fixed escape and class boundaries script tokens"
  let some invocation := RegExpUnitEscape.parse tokens | throwError "unsupported Unicode fixed escape and class boundaries script"
  let p := RegExpTemplateBlocks.split body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (p,p.left p.widths,p.middle p.widths,p.right p.widths,p.last p.widths,tokens,invocation,p.widths))

open Lean Meta in
elab "regExpUnitEscapeRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnitEscape.lexAll body | throwError "unsupported raw expression tokens"
  let some p := RegExpUnitEscape.parse ts | throwError "unsupported raw expression table"
  let mut current := RegExpRawUnits.initial
  let mut before := mkConst ``RegExpRawUnits.root
  let mut suffix := p.valid
  let mut checks : List (Expr × Expr × Expr × Expr) := []
  while !suffix.isEmpty do
    let group := suffix.take 4
    let some next := RegExpRawUnits.walk current group | throwError "invalid raw expression result"
    let change := Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta current next))
    let after := mkApp2 (mkConst ``RegExpRawUnits.Ticket.extend) before change
    let rows := Lean.ShareCommon.shareCommon (toExpr group)
    let lhs := mkApp2 (mkConst ``RegExpRawUnits.part) before rows
    let rhs := mkApp (mkConst ``RegExpRawUnits.Ticket.result) after
    let confirmed := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
    suffix := suffix.drop 4
    checks := (rows,before,after,confirmed)::checks
    before := after
    current := next
  let mut proof := mkApp (mkConst ``RegExpUnitEscape.end_ok) before
  let mut table := toExpr ([] : RegExpRawUnits.Program)
  for (rows,x,y,confirmed) in checks do
    let tail := table
    table := mkApp2 (mkConst ``RegExpUnitEscape.join) rows tail
    let merge := mkAppN (mkConst ``RegExpUnitEscape.merge) #[rows,tail,x,y,confirmed,proof]
    let claim := mkApp2 (mkConst ``RegExpUnitEscape.passed) x table
    proof := mkConst (← mkAuxLemma [] (← mkEq claim (toExpr true)) merge)
  let value := Lean.ShareCommon.shareCommon (toExpr p)
  let errors := mkApp (mkConst ``RegExpUnitEscape.badRows) value
  let truth := toExpr true
  let faults := mkConst (← mkAuxLemma [] (← mkEq errors truth) (← mkEqRefl truth))
  return mkApp3 (mkConst ``RegExpUnitEscape.begin_ok) value proof faults
