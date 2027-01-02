import ReplayBasis
import Test262TypedNaNCopy
import FlowTypedNaNCopyFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedNaNCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedNaNCopy.lexAll body | throwError "unsupported typedNaNCopy token"
  let some p := TypedNaNCopy.parse ts | throwError "unsupported typedNaNCopy script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
