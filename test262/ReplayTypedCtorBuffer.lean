import ReplayBasis
import Test262TypedCtorBuffer
import FlowTypedCtorBufferFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCtorBufferSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorBuffer.lexAll body | throwError "unsupported typedCtorBuffer token"
  let some p := TypedCtorBuffer.parse ts | throwError "unsupported typedCtorBuffer script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
