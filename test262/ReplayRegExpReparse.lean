import ReplayBasis
import Test262RegExpReparse

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpReparseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpReparse.lexAll body | throwError "unsupported RegExp reparse in Unicode mode script tokens"
  let some invocation := RegExpReparse.parse tokens | throwError "unsupported RegExp reparse in Unicode mode script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
