import ReplayBasis
import Test262StringRawAssign
import FlowClassStringRawAssignFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringRawAssignSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringRawAssign.lexAll body | throwError "unsupported String.raw reassignments script tokens"
  let some invocation := StringRawAssign.parse tokens | throwError "unsupported String.raw reassignments script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
