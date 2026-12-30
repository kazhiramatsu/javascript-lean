import ReplayBasis
import Test262StringReplaceStatics

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringReplaceStaticsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringReplaceStatics.lexAll body | throwError "unsupported String replacement preserving legacy RegExp statics script tokens"
  let some invocation := StringReplaceStatics.parse tokens | throwError "unsupported String replacement preserving legacy RegExp statics script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
