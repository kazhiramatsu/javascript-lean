import ReplayBasis
import Test262TypedCtorProto
import FlowTypedCtorProtoFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCtorProtoSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorProto.lexAll body | throwError "unsupported typedCtorProto token"
  let some p := TypedCtorProto.parse ts | throwError "unsupported typedCtorProto script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
