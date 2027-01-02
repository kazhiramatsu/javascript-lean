import ReplayBasis
import JModelAsyncWaitBoundary
import Test262AsyncAtomicBoundary

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicBoundary%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicBoundary.lex body | throwError "unsupported AsyncAtomicBoundary token"
  let some p := AsyncAtomicBoundary.parse ts | throwError "invalid AsyncAtomicBoundary test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
