import ReplayBasis
import JModelCallbackBrands
import JModelCallbackEdge
import JModelArraySearchInputs
import JModelArraySearchOffset
import JModelArraySearchBarrier
import JModelArraySearchIncludes
import JModelArraySearchAt
import Test262ArrayAt
import Test262ArrayIncludes
import Test262ArrayHas
import Test262ArrayProbes
import Test262ArrayOffset
import Test262ArrayNeedle
import Test262ArrayHost
import Test262ArrayEdge
import Test262ArrayBrands
import FlowArrayHasFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayBrandsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBrands.lexAll body | throwError "unsupported arrayBrands token"
  let some p := ArrayBrands.parse ts | throwError "unsupported arrayBrands script"
  return Lean.toExpr (ts,p)

elab "arrayEdgeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayEdge.lexAll body | throwError "unsupported arrayEdge token"
  let some p := ArrayEdge.parse ts | throwError "unsupported arrayEdge script"
  return Lean.toExpr (ts,p)

elab "arrayEdgeCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayEdge.lexAll body | throwError "unsupported arrayEdgeCompare token"
  let some p := ArrayEdge.parse ts | throwError "unsupported arrayEdgeCompare script"
  return Lean.toExpr (ts,p)

elab "arrayHostSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHost.lexAll body | throwError "unsupported arrayHost token"
  let some p := ArrayHost.parse ts | throwError "unsupported arrayHost script"
  return Lean.toExpr (ts,p)

elab "arrayNeedleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayNeedle.lexAll body | throwError "unsupported arrayNeedle token"
  let some p := ArrayNeedle.parse ts | throwError "unsupported arrayNeedle script"
  return Lean.toExpr (ts,p)

elab "arrayOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOffset.lexAll body | throwError "unsupported arrayOffset token"
  let some p := ArrayOffset.parse ts | throwError "unsupported arrayOffset script"
  return Lean.toExpr (ts,p)

elab "arrayProbesSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayProbes.lexAll body | throwError "unsupported arrayProbesSloppy token"
  let some p := ArrayProbes.parse ts | throwError "unsupported arrayProbesSloppy script"
  return Lean.toExpr (ts,p)

elab "arrayHasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHas.lexAll body | throwError "unsupported arrayHas token"
  let some p := ArrayHas.parse ts | throwError "unsupported arrayHas script"
  return Lean.toExpr (ts,p)

elab "arrayIncludesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayIncludes.lexAll body | throwError "unsupported arrayIncludes token"
  let some p := ArrayIncludes.parse ts | throwError "unsupported arrayIncludes script"
  return Lean.toExpr (ts,p)

elab "arrayIncludesCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayIncludes.lexAll body | throwError "unsupported arrayIncludesCompare token"
  let some p := ArrayIncludes.parse ts | throwError "unsupported arrayIncludesCompare script"
  return Lean.toExpr (ts,p)

elab "arrayAtSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayAt.lexAll body | throwError "unsupported arrayAt token"
  let some p := ArrayAt.parse ts | throwError "unsupported arrayAt script"
  return Lean.toExpr (ts,p)
