import ReplayBasis
import Test262LiteralSpace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "literalSpace%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LiteralSpace.lex body | throwError "expected a separated RegExp literal"
  let some p := LiteralSpace.parse ts | throwError "unsupported literal in this context"
  unless p.literal = LiteralSpace.sample.literal do
    throwError "unsupported RegExp readback probe"
  return Lean.toExpr ts
