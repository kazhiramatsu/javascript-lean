import ReplayBasis
import Test262StringSearchUnits
import FlowClassStringSearchUnitsFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringSearchUnitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringSearchUnits.lexAll body | throwError "unsupported raw UTF-16 String search script tokens"
  let some invocation := StringSearchUnits.parse tokens | throwError "unsupported raw UTF-16 String search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
