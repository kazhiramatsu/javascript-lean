import ReplayBasis
import Test262TypedChangeKind
import FlowTypedChangeKindFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedChangeKindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedChangeKind.lexAll body | throwError "unsupported typedChangeKind token"
  let some p := TypedChangeKind.parse ts | throwError "unsupported typedChangeKind script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
