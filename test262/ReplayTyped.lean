import ReplayBasis
import JModelTypedDirectFile
import Test262TypedArrayBigConversion
import Test262TypedArrayUpdateDetach
import Test262TypedArrayUpdate
import Test262TypedArrayDirectWrite
import Test262TypedArrayIndexRealm
import Test262TypedArrayDelete
import Test262TypedArrayOrdinary
import Test262TypedArrayIndex
import Test262TypedArrayResize
import Test262TypedArrayDetach
import Test262TypedArrayConcrete
import Test262TypedArrayInheritance
import Test262TypedArrayConstructor
import Test262TypedArrayProperty
import Test262TypedArrayBrand
import FlowTypedArrayBrandFile
import FlowTypedArrayPropertyFile
import FlowTypedArrayInheritanceFile
import FlowTypedOrdinaryFile
import FlowTypedIndexFile
import FlowTypedUpdateFile
import FlowTypedArrayDetachFile
import FlowTypedUpdateDetachFile
import FlowTypedDeleteFile
import FlowTypedArrayResizeFile
import FlowTypedIndexRealmFile
import FlowTypedArrayConstructorFile
import FlowTypedArrayConcreteFile
import FlowTypedArrayBigConversionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedArrayConcreteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayConcrete.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayConcrete.parse ts | throwError "unsupported typed array script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayInheritanceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayInheritance.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayInheritance.parse ts | throwError "unsupported typed array script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported typed array constructor token"
  let some p := TypedArrayConstructors.parse ts | throwError "unsupported typed array constructor program"
  return Lean.toExpr (ts,p)

elab "typedArrayPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayProperties.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayProperties.parse ts | throwError "unsupported typed array script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayBrands.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayBrands.parse ts | throwError "unsupported typed array script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayDetach.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayDetach.parse ts | throwError "unsupported typed array detach script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayResize.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayResize.parse ts | throwError "unsupported typed array resize script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayIndex.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayIndex.parse ts | throwError "unsupported typed-array index script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayOrdinarySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayOrdinary.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayOrdinary.parse ts | throwError "unsupported ordinary typed-array property script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayDeleteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayDelete.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayDelete.parse ts | throwError "unsupported typed-array delete script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayIndexRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayIndexRealm.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayIndexRealm.parse ts | throwError "unsupported cross-realm typed array script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayDirectWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayDirectWrite.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayDirectWrite.parse ts | throwError "unsupported direct typed array write script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayUpdateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayUpdate.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayUpdate.parse ts | throwError "unsupported typed array update script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayUpdateDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayUpdateDetach.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayUpdateDetach.parse ts | throwError "unsupported typed array detachment script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayResizeScan.first a,TypedArrayResizeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayBigConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayBigConversion.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayBigConversion.parse ts | throwError "unsupported typed BigInt conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,BigIntScan.first a,BigIntScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
