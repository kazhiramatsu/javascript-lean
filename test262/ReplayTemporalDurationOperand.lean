import ReplayBasis
import Test262TemporalDurationGraph
import FlowTemporalDurationOperandFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationOperandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationOperand.lexAll body | throwError "unsupported temporalDurationOperand token"
  let some p := TemporalDurationOperand.parse ts | throwError "unsupported temporalDurationOperand program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
