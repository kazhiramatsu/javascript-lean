import ReplayBasis
import Test262StringMatchGroups

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringMatchGroupsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringMatchGroups.lexAll body | throwError "unsupported match capture dictionary script tokens"
  let some invocation := StringMatchGroups.parse tokens | throwError "unsupported match capture dictionary script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpNameScan.first a,RegExpNameScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
