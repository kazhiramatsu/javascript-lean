import ReplayBasis
import JModelHtmlFile
import Test262AnnexHtml

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexHtmlSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexHtml.lexAll body | throwError "unsupported annexHtml token"
  let some p := AnnexHtml.parse ts | throwError "unsupported annexHtml program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
