import ReplayBasis
import Test262RegExpFlagEntries

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpFlagEntriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpFlagEntries.lexAll body | throwError "unsupported RegExp individual flag getter calls script tokens"
  let some invocation := RegExpFlagEntries.parse tokens | throwError "unsupported RegExp individual flag getter calls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpFlagEntriesScan.first a,RegExpFlagEntriesScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
