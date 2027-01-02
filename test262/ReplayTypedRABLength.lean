import ReplayBasis
import Test262TypedRABLength
import FlowResizeLengthFile

/-! Checking every token in the tracking scripts already needs a large
    kernel reduction. This proof process only loads the length model. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRABLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABLength.lexAll body | throwError "unsupported typedRABLength token"
  let some p := TypedRABLength.parse ts | throwError "unsupported typedRABLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
