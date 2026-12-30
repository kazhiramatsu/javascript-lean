import ReplayBasis
import Test262RegExpStickyTable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpStickyTableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpStickyTable.lexAll body | throwError "unsupported sticky cursor sweeps script tokens"
  let some invocation := RegExpStickyTable.parse tokens | throwError "unsupported sticky cursor sweeps script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpFlagEntriesScan.first a,RegExpFlagEntriesScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "regExpStickyTableRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpStickyTable.lexAll body | throwError "unsupported sticky sweep tokens"
  let some p := RegExpStickyTable.parse ts | throwError "unsupported sticky sweep"
  let truth := toExpr true
  let refl ← mkEqRefl truth
  let check := mkConst ``RegExpStickyTable.check
  let trial := mkApp (mkConst ``RegExpStickyTable.trial) (toExpr p.helper)
  let mut tail : RegExpStickyTable.Program := ⟨p.helper,[]⟩
  let mut suffix := toExpr tail
  let mut proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp check suffix) truth) refl)
  for r in p.rows.reverse do
    let row := Lean.ShareCommon.shareCommon (toExpr r)
    let test := mkConst (← mkAuxLemma [] (← mkEq (mkApp trial row) truth) refl)
    let joined := mkApp4 (mkConst ``RegExpStickyTable.next) row suffix test proof
    tail := ⟨p.helper,r :: tail.rows⟩
    suffix := Lean.ShareCommon.shareCommon (toExpr tail)
    proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp check suffix) truth) joined)
  return proof
