import ReplayBasis
import JModelImmutableWindowFile
import Test262BufferWindow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferWindow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferWindow.lex body | throwError "unsupported BufferWindow token"
  let some p := BufferWindow.parse ts | throwError "invalid BufferWindow test syntax"
  return Lean.toExpr (ts,p)
