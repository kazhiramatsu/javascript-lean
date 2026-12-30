import ReplayBasis
import Test262RegExpMatchDepth

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpMatchDepthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpMatchDepth.lexAll body | throwError "unsupported nested match indices and named pair checks script tokens"
  let some invocation := RegExpMatchDepth.parse tokens | throwError "unsupported nested match indices and named pair checks script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
