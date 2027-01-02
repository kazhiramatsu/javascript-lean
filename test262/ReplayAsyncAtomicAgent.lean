import ReplayBasis
import JModelAsyncWaitMessages
import Test262AsyncAtomicAgent

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicAgent%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicAgent.lex body | throwError "unsupported AsyncAtomicAgent token"
  let some p := AsyncAtomicAgent.parse ts | throwError "invalid AsyncAtomicAgent test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
