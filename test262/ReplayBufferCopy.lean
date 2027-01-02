import ReplayBasis
import JModelImmutableCopyFile
import Test262BufferCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferCopy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferCopy.lex body | throwError "unsupported BufferCopy token"
  let some p := BufferCopy.parse ts | throwError "invalid BufferCopy test syntax"
  return Lean.toExpr (ts,p)
