import ReplayBasis
import Test262RegExpDirectionalVar
import FlowClassRegExpDirectionVarFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpDirectionalVarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpDirectionalVar.lexAll body | throwError "unsupported stateful RegExp calls through Script bindings script tokens"
  let some invocation := RegExpDirectionalVar.parse tokens | throwError "unsupported stateful RegExp calls through Script bindings script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
