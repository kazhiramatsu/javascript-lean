import ReplayBasis
import Test262DateFieldThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "dateFieldThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateFieldThrow.lexAll body | throwError "unsupported Date argument conversion prior to calendar arithmetic script tokens"
  let some invocation := DateFieldThrow.parse tokens | throwError "unsupported Date argument conversion prior to calendar arithmetic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpPastEndScan.first a,RegExpPastEndScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
