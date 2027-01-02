import ReplayBasis
import Test262StringReplacePlain
import FlowClassPlainCounter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringReplacePlainSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringReplacePlain.lexAll body | throwError "unsupported primitive replacement script tokens"
  let some invocation := StringReplacePlain.parse tokens | throwError "unsupported primitive replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
