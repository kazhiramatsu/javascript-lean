import ReplayBasis
import Test262TypedCtorDetach
import FlowTypedCtorBufferFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCtorDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorDetach.lexAll body | throwError "unsupported typedCtorDetach token"
  let some p := TypedCtorDetach.parse ts | throwError "unsupported typedCtorDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
