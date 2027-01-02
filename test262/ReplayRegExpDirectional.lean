import ReplayBasis
import Test262RegExpDirectional
import FlowClassRegExpDirectionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpDirectionalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpDirectional.lexAll body | throwError "unsupported nested RegExp assertions and captures across directions script tokens"
  let some invocation := RegExpDirectional.parse tokens | throwError "unsupported nested RegExp assertions and captures across directions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
