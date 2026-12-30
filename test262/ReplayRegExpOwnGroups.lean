import ReplayBasis
import Test262RegExpOwnGroups

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpOwnGroupsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpOwnGroups.lexAll body | throwError "unsupported null-prototype group dictionaries after result probes script tokens"
  let some invocation := RegExpOwnGroups.parse tokens | throwError "unsupported null-prototype group dictionaries after result probes script"
  let some point := RegExpOwnGroups.candidate invocation | throwError "unsatisfied group creation prefix"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,point,a.utf8ByteSize,b.utf8ByteSize))
