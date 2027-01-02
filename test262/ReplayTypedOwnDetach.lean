import ReplayBasis
import Test262TypedOwnDetach
import FlowTypedOwnDetachFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedOwnDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedOwnDetach.lexAll body | throwError "unsupported typedOwnDetach token"
  let some p := TypedOwnDetach.parse ts | throwError "unsupported typedOwnDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
