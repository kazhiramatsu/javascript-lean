import ReplayBasis
import Test262RegExpInventory

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpInventorySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpInventory.lexAll body | throwError "unsupported RegExp accessor descriptor inventory script tokens"
  let some invocation := RegExpInventory.parse tokens | throwError "unsupported RegExp accessor descriptor inventory script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
