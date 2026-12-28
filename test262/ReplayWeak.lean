import ReplayBasis
import Test262WeakFresh
import Test262WeakConstruct
import Test262WeakTarget
import Test262WeakLife

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "weakLifeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakLife.lexAll body | throwError "unsupported weakLife token"
  let some p := WeakLife.parse ts | throwError "unsupported weakLife script"
  return Lean.toExpr (ts,p)

elab "weakTargetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakTarget.lexAll body | throwError "unsupported weakTarget token"
  let some p := WeakTarget.parse ts | throwError "unsupported weakTarget script"
  return Lean.toExpr (ts,p)

elab "weakConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakConstruct.lexAll body | throwError "unsupported weakConstruct token"
  let some p := WeakConstruct.parse ts | throwError "unsupported weakConstruct script"
  return Lean.toExpr (ts,p)

elab "weakFreshSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakFresh.lexAll body | throwError "unsupported weakFresh token"
  let some p := WeakFresh.parse ts | throwError "unsupported weakFresh script"
  return Lean.toExpr (ts,p)
