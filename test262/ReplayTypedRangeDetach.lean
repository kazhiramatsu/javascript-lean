import ReplayBasis
import Test262TypedRangeDetach
import FlowTypedRangeDetachFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRangeDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRangeDetach.lexAll body | throwError "unsupported typedRangeDetach token"
  let some p := TypedRangeDetach.parse ts | throwError "unsupported typedRangeDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
