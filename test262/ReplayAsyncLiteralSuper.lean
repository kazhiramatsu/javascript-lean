import ReplayBasis
import JModelAsyncSuperFile
import Test262AsyncLiteralSuper

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncLiteralSuper%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncLiteralSuper.lex body | throwError "unsupported AsyncLiteralSuper token"
  let some p := AsyncLiteralSuper.parse ts | throwError "invalid AsyncLiteralSuper test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
