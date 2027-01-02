import ReplayBasis
import Test262DataViewPrimitive
import Test262DataViewShared
import Test262DataViewAccess
import Test262DataViewDetachEdition
import Test262DataViewHelpers
import Test262DataViewEdition
import Test262DataViewDirect
import Test262DataViewConstruct
import Test262DataViewResize
import Test262DataViewBytes
import Test262DataViewDetach
import Test262DataViewRange
import Test262DataViewBrand
import FlowDataViewRangeFile
import FlowDataViewDetachFile
import FlowDataViewBytesFile
import FlowDataViewSharedFile
import FlowDataViewBrandFile
import FlowDataViewDirectFile
import FlowDataViewReflectFile
import FlowDataViewResizeFile
import FlowDataViewAccessFile
import FlowDataViewPrimitiveFile
import FlowDataViewHelpersFile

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

elab "dataViewConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewConstruct.lexAll body | throwError "unsupported token"
  let some ss := DataViewConstruct.parse ts | throwError "unsupported DataView construction script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewDirectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewDirect.lexAll body | throwError "unsupported token"
  let some ss := DataViewDirect.parse ts | throwError "unsupported direct DataView script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewEditionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewEdition.lexAll body | throwError "unsupported token"
  let some ss := DataViewEdition.parse ts | throwError "unsupported DataView metadata boundary script"
  let some hit := DataViewEdition.diagnose ss | throwError "expected a mismatch"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,hit,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewHelpersSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewHelpers.lexAll body | throwError "unsupported token"
  let some ss := DataViewHelpers.parse ts | throwError "unsupported DataView helper script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewDetachEditionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewDetachEdition.lexAll body | throwError "unsupported token"
  let some ss := DataViewDetachEdition.parse ts | throwError "unsupported DataView metadata boundary script"
  let some hit := DataViewDetachEdition.diagnose ss | throwError "expected a mismatch"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,hit,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewAccess.lexAll body | throwError "unsupported token"
  let some ss := DataViewAccess.parse ts | throwError "unsupported DataView access script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewSharedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewShared.lexAll body | throwError "unsupported token"
  let some ss := DataViewShared.parse ts | throwError "unsupported DataView shared-buffer script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "dataViewPrimitiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewPrimitive.lexAll body | throwError "unsupported token"
  let some ss := DataViewPrimitive.parse ts | throwError "unsupported DataView ToPrimitive script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
