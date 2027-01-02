import ReplayBasis
import JModelArraySetterFile
import FlowCallbackVariants
import Test262Setter
import Test262ObjectLiteral
import Test262ObjectDefaults
import Test262Accessor
import Test262Forward
import FlowClassLiteralSplit
import FlowClassParamHolder
import FlowClassArrayForwardFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "setterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SetterScripts.lexAll body | throwError "unsupported token"
  let some ss := SetterScripts.parse ts | throwError "unsupported array setter program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "objectLiteralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectLiteral.lexAll body | throwError "unsupported objectLiteral token"
  let some p := ObjectLiteral.parse ts | throwError "unsupported objectLiteral script"
  return Lean.toExpr (ts,p)

elab "objectDefaultsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectDefaults.lexAll body | throwError "unsupported objectDefaults token"
  let some p := ObjectDefaults.parse ts | throwError "unsupported objectDefaults script"
  return Lean.toExpr (ts,p)

elab "accessorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AccessorScripts.lexAll body | throwError "unsupported token"
  let some ss := AccessorScripts.parse ts | throwError "unsupported array accessor program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "forwardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForwardScripts.lexAll body | throwError "unsupported token"
  let some ss := ForwardScripts.parse ts | throwError "unsupported array forwarding program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,FrameScan.first a,FrameScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
