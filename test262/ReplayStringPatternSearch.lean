import ReplayBasis
import Test262StringPatternSearch
import FlowClassStringPatternSearchFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "stringPatternSearchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringPatternSearch.lexAll body | throwError "unsupported String pattern search script tokens"
  let some invocation := StringPatternSearch.parse tokens | throwError "unsupported String pattern search script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
