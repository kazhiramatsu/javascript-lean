import ReplayBasis
import Test262TypedJoin
import FlowTypedJoinFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedJoinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedJoin.lexAll body | throwError "unsupported typedJoin token"
  let some p := TypedJoin.parse ts | throwError "unsupported typedJoin script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
