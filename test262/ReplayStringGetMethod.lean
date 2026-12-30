import ReplayBasis
import Test262StringGetMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringGetMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringGetMethod.lexAll body | throwError "unsupported String GetMethod loops with primitive and ordinary fallback script tokens"
  let some invocation := StringGetMethod.parse tokens | throwError "unsupported String GetMethod loops with primitive and ordinary fallback script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
