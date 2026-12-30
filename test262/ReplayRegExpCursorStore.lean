import ReplayBasis
import Test262RegExpCursorStore

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpCursorStoreSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpCursorStore.lexAll body | throwError "unsupported RegExp lastIndex and repeated object, fractional and integer stores script tokens"
  let some invocation := RegExpCursorStore.parse tokens | throwError "unsupported RegExp lastIndex and repeated object, fractional and integer stores script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
