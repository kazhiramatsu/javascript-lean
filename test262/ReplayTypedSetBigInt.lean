import ReplayBasis
import Test262TypedSetBigInt
import FlowTypedSetBigIntFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetBigIntSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetBigInt.lexAll body | throwError "unsupported typedSetBigInt token"
  let some p := TypedSetBigInt.parse ts | throwError "unsupported typedSetBigInt script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
