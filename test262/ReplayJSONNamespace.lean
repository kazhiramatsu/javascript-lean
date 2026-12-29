import ReplayBasis
import Test262JSONNamespace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonNamespaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONNamespace.lexAll body | throwError "unsupported JSON namespace script tokens"
  let some invocation := JSONNamespace.parse tokens | throwError "unsupported JSON namespace script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
