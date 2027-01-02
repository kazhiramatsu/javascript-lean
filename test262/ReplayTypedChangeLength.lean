import ReplayBasis
import Test262TypedChangeLength
import FlowTypedChangeLengthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedChangeLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedChangeLength.lexAll body | throwError "unsupported typedChangeLength token"
  let some p := TypedChangeLength.parse ts | throwError "unsupported typedChangeLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
