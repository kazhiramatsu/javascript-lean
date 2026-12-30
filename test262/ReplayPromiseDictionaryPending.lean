import ReplayBasis
import Test262PromiseDictionaryPending

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionaryPendingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionaryPending.lexAll body | throwError "unsupported promiseDictionaryPending token"
  let some p := PromiseDictionaryPending.parse ts | throwError "unsupported promiseDictionaryPending script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
