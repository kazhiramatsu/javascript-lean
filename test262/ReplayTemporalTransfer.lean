import ReplayBasis
import Test262TemporalTransfer
import FlowTemporalTransferFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalTransferSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalTransfer.lexAll body | throwError "unsupported temporalTransfer token"
  let some p := TemporalTransfer.parse ts | throwError "unsupported temporalTransfer program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
