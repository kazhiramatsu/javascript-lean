import ReplayBasis
import Test262TypedJoinDetach
import FlowTypedJoinDetachFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedJoinDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedJoinDetach.lexAll body | throwError "unsupported typedJoinDetach token"
  let some p := TypedJoinDetach.parse ts | throwError "unsupported typedJoinDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
