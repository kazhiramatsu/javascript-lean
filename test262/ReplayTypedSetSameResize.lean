import ReplayBasis
import Test262TypedSetSameResize
import FlowTypedSetSameResizeFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetSameResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetSameResize.lexAll body | throwError "unsupported typedSetSameResize token"
  let some p := TypedSetSameResize.parse ts | throwError "unsupported typedSetSameResize script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
