import ReplayBasis
import Test262RegExpSymbolSplit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpSymbolSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSymbolSplit.lexAll body | throwError "unsupported RegExp symbol split with JSON serialization script tokens"
  let some invocation := RegExpSymbolSplit.parse tokens | throwError "unsupported RegExp symbol split with JSON serialization script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpSymbolSplitScan.first a,RegExpSymbolSplitScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "regExpSymbolSplitSteps%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSymbolSplit.lexAll body | throwError "unsupported split tokens"
  let some p := RegExpSymbolSplit.parse ts | throwError "unsupported split script"
  let some first := RegExpSymbolCall.prepare p.header | throwError "unconfirmed metadata"
  let header := Lean.ShareCommon.shareCommon (toExpr p.header)
  let initial := Lean.ShareCommon.shareCommon (toExpr (RegExpSymbolSplit.pack first))
  let firstOut := mkApp (mkConst ``RegExpSymbolSplit.Ticket.output) initial
  let start := mkApp (mkConst ``RegExpSymbolCall.prepare) header
  let prepared := mkConst (← mkAuxLemma [] (← mkEq start firstOut) (← mkEqRefl firstOut))
  let mut steps : List (RegExpSymbolSplit.Row × Expr × Expr × Expr) := []
  let mut last := first
  let mut previous := initial
  for x in p.rows do
    let some (j,middle) := RegExpSymbolSplit.produce p.header last x | throwError "split call failed"
    let some next := RegExpSymbolSplit.emit j middle x.expected | throwError "serialization failed"
    let row := Lean.ShareCommon.shareCommon (toExpr x)
    let after := Lean.ShareCommon.shareCommon (toExpr (RegExpSymbolSplit.pack next))
    let mid := Lean.ShareCommon.shareCommon (toExpr (RegExpSymbolSplit.pack middle))
    let before := mkApp (mkConst ``RegExpSymbolSplit.Ticket.snapshot) previous
    let result := mkApp (mkConst ``RegExpSymbolSplit.Ticket.output) after
    let stage := mkApp2 (mkConst ``RegExpSymbolSplit.Ticket.pair) (toExpr j) mid
    let firstStep := mkApp3 (mkConst ``RegExpSymbolSplit.produce) header before row
    let produced := mkConst (← mkAuxLemma [] (← mkEq firstStep stage) (← mkEqRefl stage))
    let world := mkApp (mkConst ``RegExpSymbolSplit.Ticket.snapshot) mid
    let nextStep := mkApp3 (mkConst ``RegExpSymbolSplit.emit) (toExpr j) world (toExpr x.expected)
    let emitted := mkConst (← mkAuxLemma [] (← mkEq nextStep result) (← mkEqRefl result))
    let step := mkApp3 (mkConst ``RegExpSymbolSplit.step) header before row
    let joined := mkAppN (mkConst ``RegExpSymbolSplit.combineStep)
      #[header,row,previous,mid,after,toExpr j,produced,emitted]
    let proof := mkConst (← mkAuxLemma [] (← mkEq step result) joined)
    steps := (x,previous,after,proof)::steps
    previous := after
    last := next
  let truth := toExpr true
  let refl ← mkEqRefl truth
  let rem := mkApp (mkConst ``RegExpSymbolSplit.remainder) header
  let mut tail : List RegExpSymbolSplit.Row := []
  let mut rows := toExpr tail
  let mut proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp2 rem previous rows) truth) refl)
  for (x,h,t,done) in steps do
    let join := mkApp7 (mkConst ``RegExpSymbolSplit.continueRows) header h t (toExpr x) rows done proof
    tail := x::tail
    rows := Lean.ShareCommon.shareCommon (toExpr tail)
    proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp2 rem h rows) truth) join)
  return mkApp5 (mkConst ``RegExpSymbolSplit.finish) (Lean.ShareCommon.shareCommon (toExpr p))
    initial refl prepared proof
