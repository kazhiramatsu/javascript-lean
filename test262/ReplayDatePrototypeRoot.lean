import ReplayBasis
import Test262DatePrototypeRoot

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "datePrototypeRootSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DatePrototypeRoot.lexAll body | throwError "unsupported Date.prototype inheritance and ordinary instanceof script tokens"
  let some invocation := DatePrototypeRoot.parse tokens | throwError "unsupported Date.prototype inheritance and ordinary instanceof script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
