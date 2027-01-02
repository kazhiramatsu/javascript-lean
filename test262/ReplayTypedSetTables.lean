import ReplayBasis
import Test262TypedSetTables
import FlowTypedSetTablesFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetTablesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetTables.lexAll body | throwError "unsupported typedSetTables token"
  let some p := TypedSetTables.parse ts | throwError "unsupported typedSetTables script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
