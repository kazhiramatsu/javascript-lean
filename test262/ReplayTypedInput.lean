import ReplayBasis
import Test262TypedInput
import FlowTypedInputFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedInputSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedInput.lexAll body | throwError "unsupported typedInput token"
  let some p := TypedInput.parse ts | throwError "unsupported typedInput script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
