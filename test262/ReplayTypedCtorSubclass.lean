import ReplayBasis
import Test262TypedCtorSubclass
import FlowTypedCtorSubclassFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCtorSubclassSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorSubclass.lexAll body | throwError "unsupported typedCtorSubclass token"
  let some p := TypedCtorSubclass.parse ts | throwError "unsupported typedCtorSubclass script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
