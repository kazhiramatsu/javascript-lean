import ReplayBasis
import Test262LiteralProto

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "literalProto%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LiteralProto.lex body | throwError "unsupported LiteralProto token"
  let some p := LiteralProto.parse ts | throwError "invalid LiteralProto test syntax"
  return Lean.toExpr (ts,p)
