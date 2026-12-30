import ReplayBasis
import Test262RegExpExecMatrix

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpExecMatrixSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpExecMatrix.lexAll body | throwError "unsupported cursor redefinition during RegExp.exec script tokens"
  let some invocation := RegExpExecMatrix.parse tokens | throwError "unsupported cursor redefinition during RegExp.exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "regExpExecMatrixRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecMatrix.lexAll body | throwError "unsupported matrix tokens"
  let some p := RegExpExecMatrix.parse ts | throwError "unsupported matrix"
  let truth := toExpr true
  let refl ← mkEqRefl truth
  let check := mkConst ``RegExpExecMatrix.check
  let trial := mkApp (mkConst ``RegExpExecMatrix.trial) (toExpr p.body)
  let mut tail : RegExpExecMatrix.Program := ⟨p.body,[]⟩
  let mut suffix := toExpr tail
  let mut proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp check suffix) truth) refl)
  for r in p.rows.reverse do
    let row := toExpr r
    let test := mkConst (← mkAuxLemma [] (← mkEq (mkApp trial row) truth) refl)
    let joined := mkApp4 (mkConst ``RegExpExecMatrix.next) row suffix test proof
    tail := ⟨p.body,r :: tail.rows⟩
    suffix := Lean.ShareCommon.shareCommon (toExpr tail)
    proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp check suffix) truth) joined)
  return proof
