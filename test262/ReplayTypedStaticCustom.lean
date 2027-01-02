import ReplayBasis
import Test262TypedStaticCustom
import FlowTypedStaticCustomFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedStaticCustomSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedStaticCustom.lexAll body | throwError "unsupported typedStaticCustom token"
  let some p := TypedStaticCustom.parse ts | throwError "unsupported typedStaticCustom script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
