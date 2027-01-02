import ReplayBasis
import Test262AnnexScript
import FlowAnnexScriptFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexScript%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexScript.lex body | throwError "unsupported Annex B annexScript token"
  let some p := AnnexScript.parse ts | throwError "invalid Annex B annexScript test syntax"
  return Lean.toExpr (ts,p)
