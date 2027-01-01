import ReplayBasis
import Test262SymbolConversion
import Test262SymbolInstance
import Test262SymbolAutoBox
import Test262WrapperConversion
import Test262SymbolWrite
import Test262SymbolDescriptor
import Test262SymbolRealm
import Test262SymbolRegistry
import Test262SymbolRegistryRealm
import Test262SymbolMethod
import FlowClassSymbolRealmFile
import FlowClassSymbolRegistryFile
import FlowClassSymbolMethodFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "symbolRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolRealm.lexAll body | throwError "unsupported token"
  let some ss := SymbolRealm.parse ts | throwError "unsupported well-known symbol script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolRegistrySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolRegistry.lexAll body | throwError "unsupported token"
  let some ss := SymbolRegistry.parse ts | throwError "unsupported Symbol registry script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolRegistryRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolRegistryRealm.lexAll body | throwError "unsupported token"
  let some ss := SymbolRegistryRealm.parse ts | throwError "unsupported symbol registry realm script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolMethod.lexAll body | throwError "unsupported token"
  let some ss := SymbolMethod.parse ts | throwError "unsupported Symbol prototype script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolDescriptor.lexAll body | throwError "unsupported token"
  let some ss := SymbolDescriptor.parse ts | throwError "unsupported Symbol descriptor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolWrite.lexAll body | throwError "unsupported token"
  let some ss := SymbolWrite.parse ts | throwError "unsupported Symbol assignment script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "wrapperConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WrapperConversion.lexAll body | throwError "unsupported token"
  let some ss := WrapperConversion.parse ts | throwError "unsupported wrapper conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,WrapperScan.first a,WrapperScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolAutoBoxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolAutoBox.lexAll body | throwError "unsupported token"
  let some ss := SymbolAutoBox.parse ts | throwError "unsupported symbol autobox script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolInstanceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolInstance.lexAll body | throwError "unsupported token"
  let some ss := SymbolInstance.parse ts | throwError "unsupported symbol instance script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "symbolConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SymbolConversion.lexAll body | throwError "unsupported token"
  let some ss := SymbolConversion.parse ts | throwError "unsupported symbol conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
