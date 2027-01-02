import ReplayBasis
import JModelAsiCallFile
import Test262AsiCall

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asiCallSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Asi.lexAll body | throwError "unsupported Script token"
  let some program := Asi.Call.parse ts | throwError "unrecognized ASI statement"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,program))
