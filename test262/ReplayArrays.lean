import ReplayBasis
import JModelArrayLiteralFile
import Test262Array
import Test262IsArray
import Test262Literal
import FlowClassArrayFile
import FlowClassArrayBrandFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayScriptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayScripts.lexAll body | throwError "unsupported token"
  let some ss := ArrayScripts.parse ts | throwError "unsupported array program"
  return Lean.toExpr (ts, ss)

elab "isArrayScriptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IsArrayScripts.lexAll body | throwError "unsupported token"
  let some ss := IsArrayScripts.parse ts | throwError "unsupported array program"
  return Lean.toExpr (ts, ss)

elab "literalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LiteralScripts.lexAll body | throwError "unsupported token"
  let some ss := LiteralScripts.parse ts | throwError "unsupported nested literal program"
  return Lean.toExpr (ts, ss)
