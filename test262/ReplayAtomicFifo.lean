import ReplayBasis
import Test262AtomicFifo

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicFifo%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicFifo.lex body | throwError "unsupported AtomicFifo token"
  let some p := AtomicFifo.parse ts | throwError "invalid AtomicFifo test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
