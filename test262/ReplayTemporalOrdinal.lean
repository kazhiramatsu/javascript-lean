import ReplayBasis
import Test262TemporalOrdinal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "temporalOrdinalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := TemporalOrdinal.lexAll body | throwError "unsupported ordinal month script tokens"
  let some invocation := TemporalOrdinal.parse tokens | throwError "unsupported ordinal month script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
