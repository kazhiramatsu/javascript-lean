import ReplayBasis
import Test262Field
import FlowAsyncElementsFieldsFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "fieldPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Fields.lexAll body | throwError "unsupported fieldProperties token"
  let some p := Classes.Fields.parse ts | throwError "unsupported fieldProperties script"
  return Lean.toExpr (ts,p)
