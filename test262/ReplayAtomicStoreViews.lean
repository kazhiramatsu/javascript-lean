import ReplayBasis
import JModelAtomicStoreFile
import Test262AtomicStoreViews

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicStoreViews%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicStoreViews.lex body | throwError "unsupported AtomicStoreViews token"
  let some p := AtomicStoreViews.parse ts | throwError "invalid AtomicStoreViews test syntax"
  return Lean.toExpr (ts,p)
