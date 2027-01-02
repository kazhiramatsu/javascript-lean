import ReplayBasis
import Test262ArrayFlat
import JModelArrayClient
import JModelFlatCalls

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayFlatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlat.lexAll body | throwError "unsupported arrayFlat token"
  let some p := ArrayFlat.parse ts | throwError "unsupported arrayFlat script"
  return Lean.toExpr (ts,p)

elab "arrayFlatCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlat.lexAll body | throwError "unsupported arrayFlatCompare token"
  let some p := ArrayFlat.parse ts | throwError "unsupported arrayFlatCompare script"
  return Lean.toExpr (ts,p)

elab "arrayFlatStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlat.lexAll body | throwError "unsupported arrayFlatStrict token"
  let some p := ArrayFlat.parse ts | throwError "unsupported arrayFlatStrict script"
  return Lean.toExpr (ts,p)
