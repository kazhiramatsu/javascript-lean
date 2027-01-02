import ReplayBasis
import Test262TypedIterPair
import FlowTypedIterPairFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedIterPairSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedIterPair.lexAll body | throwError "unsupported typedIterPair token"
  let some p := TypedIterPair.parse ts | throwError "unsupported typedIterPair script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
