import ReplayBasis
import Test262StringPatternDirect
import FlowClassStringPatternDirectFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringPatternDirectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringPatternDirect.lexAll body | throwError "unsupported String search and direct returns script tokens"
  let some invocation := StringPatternDirect.parse tokens | throwError "unsupported String search and direct returns script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
