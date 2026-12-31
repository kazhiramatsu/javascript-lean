import ReplayBasis
import Test262RegExpPastEnd

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpPastEndSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpPastEnd.lexAll body | throwError "unsupported out-of-range lastIndex probes script tokens"
  let some invocation := RegExpPastEnd.parse tokens | throwError "unsupported out-of-range lastIndex probes script"
  let some entries := RegExpPastEnd.values RegExpPastEnd.power invocation.indices | throwError "unsupported cursor expressions"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpPastEndScan.first a,RegExpPastEndScan.second a b,tokens,invocation,entries,a.utf8ByteSize,b.utf8ByteSize))
