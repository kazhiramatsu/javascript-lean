import ReplayBasis
import JModelArraySortAlphabet
import Test262ArrayAlphabet

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayAlphabetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayAlphabet.lexAll body | throwError "unsupported arrayAlphabet token"
  let some p := ArrayAlphabet.parse ts | throwError "unsupported arrayAlphabet script"
  return Lean.toExpr (ts,p)
