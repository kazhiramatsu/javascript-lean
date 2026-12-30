import ReplayBasis
import Test262RegExpFlagArgument

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpFlagArgumentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpFlagArgument.lexAll body | throwError "unsupported RegExp flag replacement and Annex B compile script tokens"
  let some invocation := RegExpFlagArgument.parse tokens | throwError "unsupported RegExp flag replacement and Annex B compile script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
