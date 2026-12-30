import ReplayBasis
import Lean.Meta.Tactic.AuxLemma
import Test262RegExpUGrammarCuts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpUGrammarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpUGrammar.lexAll body | throwError "unsupported Unicode syntax and mixed observations script tokens"
  let some invocation := RegExpUGrammar.parse tokens | throwError "unsupported Unicode syntax and mixed observations script"
  let p := RegExpTemplateBlocks.split body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (p,p.left p.widths,p.middle p.widths,p.right p.widths,p.last p.widths,tokens,invocation,p.widths))

open Lean Meta in
elab "regExpUGrammarRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUGrammar.lexAll body | throwError "unsupported Unicode syntax and mixed observations tokens"
  let some p := RegExpUGrammar.parse ts | throwError "unsupported Unicode syntax and mixed observations table"
  let mut current := RegExpRawUnits.initial
  let mut before := mkConst ``RegExpRawUnits.root
  let mut suffix := p
  let mut checks : List (Expr × Expr × Expr × Expr) := []
  while !suffix.isEmpty do
    let group := suffix.take 4
    let some next := RegExpUGrammar.walk current group | throwError "invalid raw expression result"
    let change := Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta current next))
    let after := mkApp2 (mkConst ``RegExpRawUnits.Ticket.extend) before change
    let rows := Lean.ShareCommon.shareCommon (toExpr group)
    let lhs := mkApp2 (mkConst ``RegExpUGrammar.part) before rows
    let rhs := mkApp (mkConst ``RegExpRawUnits.Ticket.result) after
    let confirmed := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
    suffix := suffix.drop 4
    checks := (rows,before,after,confirmed)::checks
    before := after
    current := next
  let mut proof := mkApp (mkConst ``RegExpUGrammar.end_ok) before
  let mut table := toExpr ([] : RegExpUGrammar.Program)
  for (rows,x,y,confirmed) in checks do
    let tail := table
    table := mkApp2 (mkConst ``RegExpUGrammar.join) rows tail
    let merge := mkAppN (mkConst ``RegExpUGrammar.merge) #[rows,tail,x,y,confirmed,proof]
    let claim := mkApp2 (mkConst ``RegExpUGrammar.passed) x table
    proof := mkConst (← mkAuxLemma [] (← mkEq claim (toExpr true)) merge)
  let value := Lean.ShareCommon.shareCommon (toExpr p)
  return mkApp2 (mkConst ``RegExpUGrammar.begin_ok) value proof
