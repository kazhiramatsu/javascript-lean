import ReplayBasis
import Test262AtomicSleep

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicSleep2023%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicSleep.lex body | throwError "unsupported AtomicSleep token"
  let some p := AtomicSleep.parse ts | throwError "invalid AtomicSleep test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
