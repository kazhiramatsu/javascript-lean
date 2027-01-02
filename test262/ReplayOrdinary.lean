import ReplayBasis
import JModelPrimitiveParentFile
import JModelPrimitiveOwnFile
import JModelLegacyFile
import JModelRadixFile
import Test262StringExotic
import Test262RadixPoisonRead
import Test262RadixAlphabetRead
import Test262RadixScript
import Test262ObjectTag
import Test262BoxedMethod
import Test262LegacyAccessors
import Test262ObjectCreateTail
import Test262ObjectCreate
import Test262ObjectLineage
import Test262PrimitiveDescriptor
import Test262PrimitiveProto
import Test262PrimitiveConstructor
import Test262PrimitiveNew
import Test262BigIntMethod
import Test262BigIntMethodRealm
import Test262BigIntConversion
import Test262BigIntWidth
import FlowClassCreateFile
import FlowClassLineageFile
import FlowClassTailFile
import FlowClassTagFile
import FlowClassBorrowFile
import FlowClassStringExoticFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "objectCreateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectCreate.lexAll body | throwError "unsupported Object.create token"
  let some p := ObjectCreate.parse ts | throwError "unsupported Object.create script"
  return Lean.toExpr (ts,p)

elab "objectLineageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectLineage.lexAll body | throwError "unsupported prototype token"
  let some p := ObjectLineage.parse ts | throwError "unsupported prototype script"
  return Lean.toExpr (ts,p)

elab "primitiveDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveDescriptor.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveDescriptor.parse ts | throwError "unsupported intrinsic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "primitiveProtoSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveProto.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveProto.parse ts | throwError "unsupported intrinsic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "primitiveConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveConstructor.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveConstructor.parse ts | throwError "unsupported primitive constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "primitiveNewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveNew.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveNew.parse ts | throwError "unsupported primitive constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntMethod.lexAll body | throwError "unsupported token"
  let some ss := BigIntMethod.parse ts | throwError "unsupported BigInt method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntMethodRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntMethodRealm.lexAll body | throwError "unsupported token"
  let some ss := BigIntMethodRealm.parse ts | throwError "unsupported cross-realm BigInt script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntConversion.lexAll body | throwError "unsupported token"
  let some ss := BigIntConversion.parse ts | throwError "unsupported BigInt conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,BigIntScan.first a,BigIntScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntWidthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntWidth.lexAll body | throwError "unsupported token"
  let some ss := BigIntWidth.parse ts | throwError "unsupported BigInt width script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "objectCreateTailSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectCreateTail.lexAll body | throwError "unsupported objectCreateTail token"
  let some p := ObjectCreateTail.parse ts | throwError "unsupported objectCreateTail script"
  return Lean.toExpr (ts,p)

elab "legacyAccessorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LegacyAccessors.lexAll body | throwError "unsupported legacyAccessors token"
  let some p := LegacyAccessors.parse ts | throwError "unsupported legacyAccessors script"
  return Lean.toExpr (ts,p)

elab "boxedMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BoxedMethod.lexAll body | throwError "unsupported token"
  let some ss := BoxedMethod.parse ts | throwError "unsupported boxed method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "objectTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectTag.lexAll body | throwError "unsupported prototype token"
  let some p := ObjectTag.parse ts | throwError "unsupported prototype script"
  return Lean.toExpr (ts,p)

elab "numberRadixSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumberRadix.lexAll body | throwError "unsupported numberRadix token"
  let some program := NumberRadix.parse ts | throwError "unsupported numberRadix syntax"
  return Lean.toExpr (ts,program)

elab "radixAlphabetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumberRadix.Alphabet.lexAll body | throwError "unsupported radixAlphabet token"
  let some program := NumberRadix.Alphabet.parse ts | throwError "unsupported radixAlphabet syntax"
  return Lean.toExpr (ts,program)

elab "radixPoisonSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumberRadix.Poison.lexAll body | throwError "unsupported radixPoison token"
  let some program := NumberRadix.Poison.parse ts | throwError "unsupported radixPoison syntax"
  return Lean.toExpr (ts,program)

elab "stringExoticSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringExotic.lexAll body | throwError "unsupported token"
  let some ss := StringExotic.parse ts | throwError "unsupported String property script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
