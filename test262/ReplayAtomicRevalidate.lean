import ReplayBasis
import JModelAtomicResizeFile
import Test262AtomicRevalidate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicRevalidate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicRevalidate.lex body | throwError "unsupported AtomicRevalidate token"
  let some p := AtomicRevalidate.parse ts | throwError "invalid AtomicRevalidate test syntax"
  return Lean.toExpr (ts,p)
