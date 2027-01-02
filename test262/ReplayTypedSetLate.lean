import ReplayBasis
import Test262TypedSetLate
import FlowTypedSetLateFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetLateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetLate.lexAll body | throwError "unsupported typedSetLate token"
  let some p := TypedSetLate.parse ts | throwError "unsupported typedSetLate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
