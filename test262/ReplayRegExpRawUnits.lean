import ReplayBasis
import Lean.Meta.Tactic.AuxLemma
import Test262RegExpRawUnitsCuts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpRawUnitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpRawUnits.lexAll body | throwError "unsupported raw and escaped surrogate pairs script tokens"
  let some invocation := RegExpRawUnits.parse tokens | throwError "unsupported raw and escaped surrogate pairs script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpTemplateScan.first a,RegExpTemplateScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "regExpRawUnitsRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpRawUnits.lexAll body | throwError "unsupported raw expression tokens"
  let some p := RegExpRawUnits.parse ts | throwError "unsupported raw expression table"
  let mut current := RegExpRawUnits.initial
  let mut before := mkConst ``RegExpRawUnits.root
  let mut suffix := p
  let mut checks : List (Expr × Expr × Expr × Expr × Expr × Expr) := []
  while !suffix.isEmpty do
    let group := suffix.take 4
    let some next := RegExpRawUnits.walk current group | throwError "invalid raw expression result"
    let change := Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta current next))
    let after := mkApp2 (mkConst ``RegExpRawUnits.Ticket.extend) before change
    let rows := Lean.ShareCommon.shareCommon (toExpr group)
    let lhs := mkApp2 (mkConst ``RegExpRawUnits.part) before rows
    let rhs := mkApp (mkConst ``RegExpRawUnits.Ticket.result) after
    let confirmed := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
    let table := Lean.ShareCommon.shareCommon (toExpr suffix)
    suffix := suffix.drop 4
    let tail := Lean.ShareCommon.shareCommon (toExpr suffix)
    checks := (table,rows,tail,before,after,confirmed)::checks
    before := after
    current := next
  let mut proof := mkApp (mkConst ``RegExpRawUnits.end_ok) before
  for (table,rows,tail,x,y,confirmed) in checks do
    let merge := mkAppN (mkConst ``RegExpRawUnits.merge) #[rows,tail,x,y,confirmed,proof]
    let claim := mkApp2 (mkConst ``RegExpRawUnits.passed) x table
    proof := mkConst (← mkAuxLemma [] (← mkEq claim (toExpr true)) merge)
  return mkApp2 (mkConst ``RegExpRawUnits.begin_ok) (Lean.ShareCommon.shareCommon (toExpr p)) proof
