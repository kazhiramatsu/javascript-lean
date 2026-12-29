import ReplayBasis
import Test262IntegrityPatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "integrityPatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IntegrityPatch.lexAll body | throwError "unsupported integrity patch script tokens"
  let some invocation := IntegrityPatch.parse tokens | throwError "unsupported integrity patch script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
