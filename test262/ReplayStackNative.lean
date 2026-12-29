import ReplayBasis
import Test262StackNative

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackNative%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackNative.lex body | throwError "unsupported StackNative token"
  let some p := StackNative.parse ts | throwError "invalid StackNative test syntax"
  return Lean.toExpr (ts,p)
