import ReplayBasis
import Test262TypedStaticMap
import FlowTypedStaticMapFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedStaticMapStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedStaticMap.lexAll body | throwError "unsupported typedStaticMapStrict token"
  let some p := TypedStaticMap.parse ts | throwError "unsupported typedStaticMapStrict script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
