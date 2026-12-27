import ReplayBasis
import Test262DataViewResize
import Test262DataViewBytes
import Test262DataViewDetach
import Test262DataViewRange
import Test262DataViewBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "dataViewDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewDetach.lexAll body | throwError "unsupported token"
  let some ss := DataViewDetach.parse ts | throwError "unsupported DataView range script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewRangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewRange.lexAll body | throwError "unsupported token"
  let some ss := DataViewRange.parse ts | throwError "unsupported DataView range script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported DataView token"
  let some p := DataViewBrand.parse ts | throwError "unsupported DataView program"
  return Lean.toExpr (ts,p)

elab "dataViewBytesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewBytes.lexAll body | throwError "unsupported token"
  let some ss := DataViewBytes.parse ts | throwError "unsupported DataView byte script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewResize.lexAll body | throwError "unsupported token"
  let some ss := DataViewResize.parse ts | throwError "unsupported DataView resize script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
