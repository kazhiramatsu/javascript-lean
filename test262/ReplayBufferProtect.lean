import ReplayBasis
import JModelImmutableProtectFile
import Test262BufferProtect

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferProtect%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferProtect.lex body | throwError "unsupported BufferProtect token"
  let some p := BufferProtect.parse ts | throwError "invalid BufferProtect test syntax"
  return Lean.toExpr (ts,p)
