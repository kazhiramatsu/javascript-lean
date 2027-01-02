import ReplayBasis
import JModelAsyncWaitFast
import Test262AsyncAtomicFast

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicFast%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicFast.lex body | throwError "unsupported AsyncAtomicFast token"
  let some p := AsyncAtomicFast.parse ts | throwError "invalid AsyncAtomicFast test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
