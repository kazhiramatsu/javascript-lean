import ReplayBasis
import Test262TemporalReplica

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalReplicaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalReplica.lexAll body | throwError "unsupported temporalReplica token"
  let some p := TemporalReplica.parse ts | throwError "unsupported temporalReplica program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
