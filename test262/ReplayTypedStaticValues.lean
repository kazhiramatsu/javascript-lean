import ReplayBasis
import Test262TypedStaticValues
import FlowTypedStaticValuesFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedStaticValuesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedStaticValues.lexAll body | throwError "unsupported typedStaticValues token"
  let some p := TypedStaticValues.parse ts | throwError "unsupported typedStaticValues script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
