import ReplayBasis
import Test262TypedSetDetach
import FlowTypedSetDetachFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetDetach.lexAll body | throwError "unsupported typedSetDetach token"
  let some p := TypedSetDetach.parse ts | throwError "unsupported typedSetDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
