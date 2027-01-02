import ReplayBasis
import Test262TypedAnswer
import FlowTypedAnswerFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedAnswerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedAnswer.lexAll body | throwError "unsupported typedAnswer token"
  let some p := TypedAnswer.parse ts | throwError "unsupported typedAnswer script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
