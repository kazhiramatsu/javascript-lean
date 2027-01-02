import ReplayBasis
import JModelImmutableAtomicFile
import Test262TypedImmutableAtomic
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedImmutableAtomicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedImmutableAtomic.lexAll body | throwError "unsupported typedImmutableAtomic token"
  let some p := TypedImmutableAtomic.parse ts | throwError "unsupported typedImmutableAtomic script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
