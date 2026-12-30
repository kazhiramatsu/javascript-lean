import ReplayBasis
import Test262RegExpGroupArgument

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpGroupArgumentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpGroupArgument.lexAll body | throwError "unsupported optional captures passed to replacement callbacks script tokens"
  let some invocation := RegExpGroupArgument.parse tokens | throwError "unsupported optional captures passed to replacement callbacks script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
