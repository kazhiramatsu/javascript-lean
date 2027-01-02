import ReplayBasis
import JModelUriFile
import Test262UriReject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriReject%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriReject.lex body | throwError "unsupported UriReject token"
  let some p := UriReject.parse ts | throwError "invalid UriReject test syntax"
  return Lean.toExpr (ts,p)
