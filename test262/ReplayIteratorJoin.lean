import ReplayBasis
import Test262IteratorJoin

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorJoinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorJoin.lexAll body | throwError "unsupported iteratorJoin token"
  let some p := IteratorJoin.parse ts | throwError "unsupported iteratorJoin script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
