import ReplayBasis
import Test262StringNormalMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringNormalMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringNormalMethod.lexAll body | throwError "unsupported guarded normalization calls script tokens"
  let some invocation := StringNormalMethod.parse tokens | throwError "unsupported guarded normalization calls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
