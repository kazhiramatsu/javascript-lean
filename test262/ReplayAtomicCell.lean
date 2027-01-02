import ReplayBasis
import JModelAtomicWordFile
import Test262AtomicCell

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicCell%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicCell.lex body | throwError "unsupported AtomicCell token"
  let some p := AtomicCell.parse ts | throwError "invalid AtomicCell test syntax"
  return Lean.toExpr (ts,p)
