import ReplayBasis
import Test262AtomicSuspend

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicSuspend2023Worker%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicSuspend.lex body | throwError "unsupported AtomicSuspend token"
  let some p := AtomicSuspend.parse true ts | throwError "invalid AtomicSuspend test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
