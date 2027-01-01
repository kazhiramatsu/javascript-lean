import ReplayBasis
import Test262TypedSpeciesGate
import FlowTypedSpeciesGateFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSpeciesGateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSpeciesGate.lexAll body | throwError "unsupported typedSpeciesGate token"
  let some p := TypedSpeciesGate.parse ts | throwError "unsupported typedSpeciesGate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
