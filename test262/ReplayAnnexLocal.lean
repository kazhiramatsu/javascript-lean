import ReplayBasis
import Test262AnnexLocalContrast
import FlowAnnexLocalFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexLocal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexLocal.lex body | throwError "unsupported Annex B annexLocal token"
  let some p := AnnexLocal.parse ts | throwError "invalid Annex B annexLocal test syntax"
  return Lean.toExpr (ts,p)
