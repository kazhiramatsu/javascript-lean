import ReplayBasis
import Test262PromiseDictionaryProperties

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionaryPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionaryProperties.lexAll body | throwError "unsupported promiseDictionaryProperties token"
  let some p := PromiseDictionaryProperties.parse ts | throwError "unsupported promiseDictionaryProperties script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
