import ReplayBasis
import JModelArrayJoinFile
import Test262ConcatSplit
import Test262EditSplit
import Test262RangeSplit
import Test262ArrayFuel
import Test262JoinSplit
import FlowClassEditFile
import FlowClassRangeFile
import FlowClassConcatFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "editSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EditScripts.lexAll body | throwError "unsupported token"
  let some ss := EditScripts.parse ts | throwError "unsupported array edit program"
  let (a,b) := ArrayScan.chunks body
  let some mid := EditScripts.execute EditScripts.initial (EditScripts.before ss)
    | throwError "unsupported array edit prefix"
  return Lean.toExpr (a,b,ArrayScan.first a,ArrayScan.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "rangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RangeScripts.lexAll body | throwError "unsupported token"
  let some ss := RangeScripts.parse ts | throwError "unsupported array range program"
  let (a,b) := ArrayScan.chunks body
  let some mid := RangeScripts.execute RangeScripts.initial (RangeScripts.before ss)
    | throwError "unsupported array range prefix"
  return Lean.toExpr (a,b,ArrayScan.first a,ArrayScan.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "concatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ConcatScripts.lexAll body | throwError "unsupported token"
  let some ss := ConcatScripts.parse ts | throwError "unsupported array concat program"
  let (a,b) := ArrayScan.chunks body
  let some mid := ConcatScripts.execute ConcatScripts.initial (ConcatScripts.before ss)
    | throwError "unsupported array concat prefix"
  return Lean.toExpr (a,b,ArrayLines.first a,ArrayLines.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "joinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JoinScripts.lexAll body | throwError "unsupported token"
  let some ss := JoinScripts.parse ts | throwError "unsupported array join program"
  let (a,b) := ArrayScan.chunks body
  let some mid := JoinScripts.execute JoinScripts.initial (JoinScripts.before ss)
    | throwError "unsupported array join prefix"
  return Lean.toExpr (a,b,ArrayLines.first a,ArrayLines.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)
