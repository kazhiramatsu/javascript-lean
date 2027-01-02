import ReplayBasis
import Test262StringLocaleFields
import FlowClassStringCompareLocaleFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringLocaleFieldsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringLocaleFields.lexAll body | throwError "unsupported locale field comparisons script tokens"
  let some invocation := StringLocaleFields.parse tokens | throwError "unsupported locale field comparisons script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
