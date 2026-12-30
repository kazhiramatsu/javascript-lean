import ReplayBasis
import Test262CommentUnits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "commentUnits%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CommentUnits.lex body | throwError "unsupported CommentUnits token"
  let some p := CommentUnits.parse ts | throwError "invalid CommentUnits test syntax"
  return Lean.toExpr (ts,p)
