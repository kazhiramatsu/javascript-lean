import ReplayBasis
import JModelUint8GuardFile
import Test262Uint8Guard

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Guard%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Guard.lex body | throwError "unsupported Uint8Guard token"
  let some p := Uint8Guard.parse ts | throwError "invalid Uint8Guard test syntax"
  return Lean.toExpr (ts,p)
