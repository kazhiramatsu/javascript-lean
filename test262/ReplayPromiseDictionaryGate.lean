import ReplayBasis
import Test262PromiseDictionaryGate

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionaryGateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionaryGate.lexAll body | throwError "unsupported promiseDictionaryGate token"
  let some p := PromiseDictionaryGate.parse ts | throwError "unsupported promiseDictionaryGate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
