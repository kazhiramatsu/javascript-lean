import ReplayBasis
import Test262ArrayFlatProxy
import Test262ArrayFlatSpecies
import Test262ArrayFlat
import Test262ArrayCut
import Test262ArrayRangeAbrupt
import Test262ArrayHook
import Test262ArrayBorrow
import Test262ArrayCopyOrder
import Test262ArrayCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCopy.lexAll body | throwError "unsupported arrayCopy token"
  let some p := ArrayCopy.parse ts | throwError "unsupported arrayCopy script"
  return Lean.toExpr (ts,p)

elab "arrayCopyCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCopy.lexAll body | throwError "unsupported arrayCopyCompare token"
  let some p := ArrayCopy.parse ts | throwError "unsupported arrayCopyCompare script"
  return Lean.toExpr (ts,p)

elab "arrayCopyOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCopyOrder.lexAll body | throwError "unsupported arrayCopyOrder token"
  let some p := ArrayCopyOrder.parse ts | throwError "unsupported arrayCopyOrder script"
  return Lean.toExpr (ts,p)

elab "arrayBorrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBorrow.lexAll body | throwError "unsupported arrayBorrow token"
  let some p := ArrayBorrow.parse ts | throwError "unsupported arrayBorrow script"
  return Lean.toExpr (ts,p)

elab "arrayBorrowCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBorrow.lexAll body | throwError "unsupported arrayBorrowCompare token"
  let some p := ArrayBorrow.parse ts | throwError "unsupported arrayBorrowCompare script"
  return Lean.toExpr (ts,p)

elab "arrayHookSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHook.lexAll body | throwError "unsupported arrayHook token"
  let some p := ArrayHook.parse ts | throwError "unsupported arrayHook script"
  return Lean.toExpr (ts,p)

elab "arrayRangeAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayRangeAbrupt.lexAll body | throwError "unsupported arrayRangeAbrupt token"
  let some p := ArrayRangeAbrupt.parse ts | throwError "unsupported arrayRangeAbrupt script"
  return Lean.toExpr (ts,p)

elab "arrayCutSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCut.lexAll body | throwError "unsupported arrayCut token"
  let some p := ArrayCut.parse ts | throwError "unsupported arrayCut script"
  return Lean.toExpr (ts,p)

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

elab "arrayFlatProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatProxy.lexAll body | throwError "unsupported arrayFlatProxy token"
  let some p := ArrayFlatProxy.parse ts | throwError "unsupported arrayFlatProxy script"
  return Lean.toExpr (ts,p)
