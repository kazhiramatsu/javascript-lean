import ReplayBasis
import Test262IntlDateEdge

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateEdgeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateEdge.lexAll body | throwError "unsupported intlDateEdge token"
  let some p := IntlDateEdge.parse ts | throwError "unsupported intlDateEdge script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
