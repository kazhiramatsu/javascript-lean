import ReplayBasis
import Test262TypedImmutableDescriptor
import FlowTypedImmutableDescriptorFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedImmutableDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedImmutableDescriptor.lexAll body | throwError "unsupported typedImmutableDescriptor token"
  let some p := TypedImmutableDescriptor.parse ts | throwError "unsupported typedImmutableDescriptor script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
