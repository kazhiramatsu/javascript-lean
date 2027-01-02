import ReplayBasis
import JModelAsyncWaitExpiry
import Test262AsyncAtomicExpiry

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicExpiry%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicExpiry.lex body | throwError "unsupported AsyncAtomicExpiry token"
  let some p := AsyncAtomicExpiry.parse ts | throwError "invalid AsyncAtomicExpiry test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
