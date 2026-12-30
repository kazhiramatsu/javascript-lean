import ReplayBasis
import Test262AnnexEscapeSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexEscapeSurface%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexEscapeSurface.lex body | throwError "unsupported AnnexEscapeSurface token"
  let some p := AnnexEscapeSurface.parse ts | throwError "invalid AnnexEscapeSurface test syntax"
  return Lean.toExpr (ts,p)
