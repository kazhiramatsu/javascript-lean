import ReplayBasis
import Test262CommentBinding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "commentBinding%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CommentBinding.lex body | throwError "unsupported CommentBinding token"
  let some p := CommentBinding.parse ts | throwError "invalid CommentBinding test syntax"
  return Lean.toExpr (ts,p)
