import ReplayBasis
import Test262PromiseDictionaryCallbacks

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionaryCallbacksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionaryCallbacks.lexAll body | throwError "unsupported promiseDictionaryCallbacks token"
  let some p := PromiseDictionaryCallbacks.parse ts | throwError "unsupported promiseDictionaryCallbacks script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
