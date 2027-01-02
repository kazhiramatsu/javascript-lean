import ReplayBasis
import Test262StrictCaller
import FlowStrictCallerFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "strictCallerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StrictCaller.lexAll body | throwError "unsupported strict caller script tokens"
  let some invocation := StrictCaller.parse tokens | throwError "unsupported strict caller script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
