import ReplayBasis
import Test262TypedCtorCopy
import FlowTypedCtorCopyFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCtorCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorCopy.lexAll body | throwError "unsupported typedCtorCopy token"
  let some p := TypedCtorCopy.parse ts | throwError "unsupported typedCtorCopy script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
