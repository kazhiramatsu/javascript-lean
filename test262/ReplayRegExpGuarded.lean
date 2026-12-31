import ReplayBasis
import Test262RegExpGuarded

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpGuardedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpGuarded.lexAll body | throwError "unsupported guarded RegExp calls script tokens"
  let some invocation := RegExpGuarded.parse tokens | throwError "unsupported guarded RegExp calls script"
  let some hints := RegExpGuarded.Replay.hints invocation |
    throwError "unsupported guarded RegExp transition"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,hints,a.utf8ByteSize,b.utf8ByteSize))
