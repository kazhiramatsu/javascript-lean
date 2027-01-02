import ReplayBasis
import JModelClassSetScript
import Test262ClassSetsRead

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
open JsProof.Test262

elab "classSetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some s := ClassSets.propose body | throwError "unsupported v-mode class expression"
  unless s.source == body do throwError "non-canonical class set source"
  return Lean.toExpr s
