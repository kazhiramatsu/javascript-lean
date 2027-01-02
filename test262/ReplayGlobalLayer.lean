import ReplayBasis
import Test262GlobalLayer
import FlowGlobalLayerFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalLayer%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalLayer.lex body | throwError "unsupported GlobalLayer token"
  let some p := GlobalLayer.parse ts | throwError "invalid GlobalLayer test syntax"
  return Lean.toExpr (ts,p)
