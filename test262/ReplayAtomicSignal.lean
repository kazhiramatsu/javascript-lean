import ReplayBasis
import Test262AtomicSignal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicSignal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicSignal.lex body | throwError "unsupported AtomicSignal token"
  let some p := AtomicSignal.parse ts | throwError "invalid AtomicSignal test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
