import ReplayBasis
import Test262TypedInputBig
import FlowTypedInputBigFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedInputBigSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedInputBig.lexAll body | throwError "unsupported typedInputBig token"
  let some p := TypedInputBig.parse ts | throwError "unsupported typedInputBig script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
