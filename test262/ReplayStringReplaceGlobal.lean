import ReplayBasis
import Test262StringReplaceGlobal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringReplaceGlobalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringReplaceGlobal.lexAll body | throwError "unsupported String global substitution script tokens"
  let some invocation := StringReplaceGlobal.parse tokens | throwError "unsupported String global substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
