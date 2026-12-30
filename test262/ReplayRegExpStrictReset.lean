import ReplayBasis
import Test262RegExpStrictReset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpStrictResetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpStrictReset.lexAll body | throwError "unsupported read-only global cursor resets script tokens"
  let some invocation := RegExpStrictReset.parse tokens | throwError "unsupported read-only global cursor resets script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
