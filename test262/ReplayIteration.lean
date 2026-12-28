import ReplayBasis
import Test262AsyncBinding
import Test262AsyncForBinding
import Test262AsyncForWritePromise

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncBindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncBinding.lexAll body | throwError "unsupported async token"
  let some p := AsyncBinding.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncBindingSharedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncBinding.lexAll body | throwError "unsupported async token"
  let some p := AsyncBinding.parse ts | throwError "unsupported async script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts, p))

elab "asyncForBindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForBinding.lexAll body | throwError "unsupported async token"
  let some p := AsyncForBinding.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncForWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForWrite.lexAll body | throwError "unsupported async token"
  let some p := AsyncForWrite.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)
