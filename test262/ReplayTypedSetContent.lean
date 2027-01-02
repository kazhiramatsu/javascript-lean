import ReplayBasis
import Test262TypedSetContent
import FlowTypedSetContentFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetContentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetContent.lexAll body | throwError "unsupported typedSetContent token"
  let some p := TypedSetContent.parse ts | throwError "unsupported typedSetContent script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
