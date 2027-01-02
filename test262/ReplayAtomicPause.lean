import ReplayBasis
import JModelAtomicPauseFile
import Test262AtomicPause

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicPause%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicPause.lex body | throwError "unsupported AtomicPause token"
  let some p := AtomicPause.parse ts | throwError "invalid AtomicPause test syntax"
  return Lean.toExpr (ts,p)
