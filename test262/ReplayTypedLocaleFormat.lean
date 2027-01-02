import ReplayBasis
import Test262TypedLocaleFormat
import FlowTypedLocaleFormatFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedLocaleFormatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedLocaleFormat.lexAll body | throwError "unsupported typedLocaleFormat token"
  let some p := TypedLocaleFormat.parse ts | throwError "unsupported typedLocaleFormat script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
