import ReplayBasis
import Test262StringPatternOrder
import FlowClassStringPatternOrderFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringPatternOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringPatternOrder.lexAll body | throwError "unsupported String pattern conversion order script tokens"
  let some invocation := StringPatternOrder.parse tokens | throwError "unsupported String pattern conversion order script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
