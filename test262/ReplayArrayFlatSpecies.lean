import ReplayBasis
import Test262ArrayFlatSpecies

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayFlatSpeciesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatSpecies.lexAll body | throwError "unsupported arrayFlatSpecies token"
  let some p := ArrayFlatSpecies.parse ts | throwError "unsupported arrayFlatSpecies script"
  return Lean.toExpr (ts,p)

elab "arrayFlatSpeciesCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatSpecies.lexAll body | throwError "unsupported arrayFlatSpeciesCompare token"
  let some p := ArrayFlatSpecies.parse ts | throwError "unsupported arrayFlatSpeciesCompare script"
  return Lean.toExpr (ts,p)

elab "arrayFlatSpeciesPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatSpecies.lexAll body | throwError "unsupported arrayFlatSpeciesProperties token"
  let some p := ArrayFlatSpecies.parse ts | throwError "unsupported arrayFlatSpeciesProperties script"
  return Lean.toExpr (ts,p)
