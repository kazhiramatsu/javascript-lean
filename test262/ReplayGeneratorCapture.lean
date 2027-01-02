import ReplayBasis
import JModelGeneratorCapture
import Test262GeneratorCapture

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "generatorCaptureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorCapture.lexAll body | throwError "unsupported generatorCapture token"
  let some p := GeneratorCapture.parse ts | throwError "unsupported generatorCapture script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
