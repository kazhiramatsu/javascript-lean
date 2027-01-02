import ReplayBasis
import Test262TypedWindowAlias
import FlowTypedWindowAliasFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedWindowAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedWindowAlias.lexAll body | throwError "unsupported typedWindowAlias token"
  let some p := TypedWindowAlias.parse .own ts | throwError "unsupported typedWindowAlias script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
