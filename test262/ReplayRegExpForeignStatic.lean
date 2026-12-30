import ReplayBasis
import Test262RegExpForeignStatic

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpForeignStaticSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpForeignStatic.lexAll body | throwError "unsupported foreign RegExp token"
  let some p := RegExpForeignStatic.parse ts | throwError "invalid foreign RegExp test syntax"
  return Lean.toExpr (ts,p)
