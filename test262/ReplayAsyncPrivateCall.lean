import ReplayBasis
import JModelAsyncPrivateFile
import Test262AsyncPrivateCall

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncPrivateCall%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPrivateCall.lex body | throwError "unsupported AsyncPrivateCall token"
  let some p := AsyncPrivateCall.parse ts | throwError "invalid AsyncPrivateCall test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
