import ReplayBasis
import Test262RegExpGroupOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpGroupOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpGroupOrder.lexAll body | throwError "unsupported ordered group property names and descriptor effects script tokens"
  let some invocation := RegExpGroupOrder.parse tokens | throwError "unsupported ordered group property names and descriptor effects script"
  let some found := RegExpGroupOrder.proposal invocation.first | throwError "first call failed"
  let some point := RegExpGroupOrder.candidate invocation | throwError "unsatisfied own name assertion"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,found,point,a.utf8ByteSize,b.utf8ByteSize))
