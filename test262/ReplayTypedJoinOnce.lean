import ReplayBasis
import Test262TypedJoinOnce
import FlowTypedJoinOnceFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedJoinOnceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedJoinOnce.lexAll body | throwError "unsupported typedJoinOnce token"
  let some p := TypedJoinOnce.parse ts | throwError "unsupported typedJoinOnce script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
