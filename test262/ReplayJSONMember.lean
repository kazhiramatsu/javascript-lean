import ReplayBasis
import JModelJSONMemberFile
import Test262JSONMember

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonMemberSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONMember.lexAll body | throwError "unsupported JSON member script tokens"
  let some invocation := JSONMember.parse tokens | throwError "unsupported JSON member script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
