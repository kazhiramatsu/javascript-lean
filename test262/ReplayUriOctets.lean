import ReplayBasis
import Test262UriOctets

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriOctets%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriOctets.lex body | throwError "unsupported UriOctets token"
  let some p := UriOctets.parse ts | throwError "invalid UriOctets test syntax"
  return Lean.toExpr (ts,p)
