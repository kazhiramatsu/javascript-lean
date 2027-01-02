import ReplayBasis
import Test262StringRawGetter
import FlowClassStringRawGetterFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringRawGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringRawGetter.lexAll body | throwError "unsupported String.raw accessor effects script tokens"
  let some invocation := StringRawGetter.parse tokens | throwError "unsupported String.raw accessor effects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
