import ReplayBasis
import Test262PromiseDictionaryTypes

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionaryTypesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionaryTypes.lexAll body | throwError "unsupported promiseDictionaryTypes token"
  let some p := PromiseDictionaryTypes.parse ts | throwError "unsupported promiseDictionaryTypes script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
