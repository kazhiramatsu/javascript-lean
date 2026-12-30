import ReplayBasis
import Test262DateMidnight

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "dateMidnightSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateMidnight.lexAll body | throwError "unsupported local and UTC Date field signs script tokens"
  let some invocation := DateMidnight.parse tokens | throwError "unsupported local and UTC Date field signs script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpPastEndScan.first a,RegExpPastEndScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
