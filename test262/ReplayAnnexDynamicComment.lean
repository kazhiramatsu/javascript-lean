import ReplayBasis
import Test262AnnexDynamicComment

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "annexDynamicCommentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := AnnexDynamicComment.lexAll body | throwError "unsupported Annex B dynamic comments script tokens"
  let some invocation := AnnexDynamicComment.parse tokens | throwError "unsupported Annex B dynamic comments script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
