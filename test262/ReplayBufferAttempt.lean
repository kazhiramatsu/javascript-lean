import ReplayBasis
import Test262BufferAttempt
import FlowBufferAttemptFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferAttempt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferAttempt.lex body | throwError "unsupported BufferAttempt token"
  let some p := BufferAttempt.parse ts | throwError "invalid BufferAttempt test syntax"
  return Lean.toExpr (ts,p)
