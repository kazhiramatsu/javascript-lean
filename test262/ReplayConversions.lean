import ReplayBasis
import Test262TypedArrayConversion
import Test262DataViewConversion
import ByteConversionValues
import FlowTypedArrayConversionFile
import FlowDataViewConversionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "dataViewConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DataViewConversion.lexAll body | throwError "unsupported token"
  let some ss := DataViewConversion.parse ts | throwError "unsupported DataView conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewScan.first a,DataViewScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "typedArrayConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedArrayConversion.lexAll body | throwError "unsupported token"
  let some ss := TypedArrayConversion.parse ts | throwError "unsupported typed-array conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayConversionScan.first a,TypedArrayConversionScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
