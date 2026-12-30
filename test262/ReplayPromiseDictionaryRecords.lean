import ReplayBasis
import Test262PromiseDictionaryRecords

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionaryRecordsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionaryRecords.lexAll body | throwError "unsupported promiseDictionaryRecords token"
  let some p := PromiseDictionaryRecords.parse ts | throwError "unsupported promiseDictionaryRecords script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
