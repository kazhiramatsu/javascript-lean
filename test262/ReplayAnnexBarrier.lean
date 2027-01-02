import ReplayBasis
import Test262AnnexBarrier
import FlowAnnexBarrierFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexBarrier%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexBarrier.lex body | throwError "unsupported Annex B scoped declaration token"
  let some p := AnnexBarrier.parse ts | throwError "invalid Annex B scoped declaration test syntax"
  return Lean.toExpr (ts,p)
