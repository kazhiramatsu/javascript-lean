import ReplayBasis
import Test262RegExpGlobalUpdate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpGlobalUpdateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpGlobalUpdate.lexAll body | throwError "unsupported writable global match cursor script tokens"
  let some invocation := RegExpGlobalUpdate.parse tokens | throwError "unsupported writable global match cursor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
