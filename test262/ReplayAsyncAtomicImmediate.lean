import ReplayBasis
import JModelAsyncWaitImmediate
import Test262AsyncAtomicImmediate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicImmediate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicImmediate.lex body | throwError "unsupported AsyncAtomicImmediate token"
  let some p := AsyncAtomicImmediate.parse ts | throwError "invalid AsyncAtomicImmediate test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
