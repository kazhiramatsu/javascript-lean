import ReplayBasis
import Test262RegExpMatchSlots

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpMatchSlotsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpMatchSlots.lexAll body | throwError "unsupported match index slots and captured slices script tokens"
  let some invocation := RegExpMatchSlots.parse tokens | throwError "unsupported match index slots and captured slices script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
