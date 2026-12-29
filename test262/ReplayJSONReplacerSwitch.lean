import ReplayBasis
import Test262JSONReplacerSwitch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonReplacerSwitchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONReplacerSwitch.lexAll body | throwError "unsupported JSON switch replacer script tokens"
  let some invocation := JSONReplacerSwitch.parse tokens | throwError "unsupported JSON switch replacer script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
