import ReplayBasis
import Test262RegExpReplaceGetter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpReplaceGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpReplaceGetter.lexAll body | throwError "unsupported getter lookup on a matched replacement key script tokens"
  let some invocation := RegExpReplaceGetter.parse tokens | throwError "unsupported getter lookup on a matched replacement key script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
