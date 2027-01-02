import ReplayBasis
import JModelAsyncWaitOrigin
import Test262AsyncAtomicDeadline

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicDeadline%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicDeadline.lex body | throwError "unsupported AsyncAtomicDeadline token"
  let some p := AsyncAtomicDeadline.parse ts | throwError "invalid AsyncAtomicDeadline test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
