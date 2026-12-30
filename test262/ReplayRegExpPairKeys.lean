import ReplayBasis
import Test262RegExpPairKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpPairKeysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpPairKeys.lexAll body | throwError "unsupported capture index pairs and property order script tokens"
  let some invocation := RegExpPairKeys.parse tokens | throwError "unsupported capture index pairs and property order script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpNameScan.first a,RegExpNameScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
