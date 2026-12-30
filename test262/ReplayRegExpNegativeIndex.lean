import ReplayBasis
import Test262RegExpNegativeIndex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpNegativeIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpNegativeIndex.lexAll body | throwError "unsupported negative lastIndex offsets from explicit powers script tokens"
  let some invocation := RegExpNegativeIndex.parse tokens | throwError "unsupported negative lastIndex offsets from explicit powers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpNegativeIndexScan.first a,RegExpNegativeIndexScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
