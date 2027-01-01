import ReplayBasis
import Test262AnnexMethods
import FlowPropertiesFile
import FlowConstructorCheckFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Source.lexAll body | throwError "unsupported token"
  let some ss := Properties.parse ts | throwError "unsupported descriptor assertion"
  return Lean.toExpr (ts, ss)

elab "annexConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported token"
  let some ss := Constructors.parse ts | throwError "unsupported constructor assertion"
  return Lean.toExpr (ts, ss)
