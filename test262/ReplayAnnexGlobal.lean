import ReplayBasis
import Test262AnnexGlobal
import FlowAnnexGlobalFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexGlobal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexGlobal.lex body | throwError "unsupported Annex B annexGlobal token"
  let some p := AnnexGlobal.parse ts | throwError "invalid Annex B annexGlobal test syntax"
  return Lean.toExpr (ts,p)
