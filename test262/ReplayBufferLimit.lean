import ReplayBasis
import Test262BufferLimit
import FlowBufferLimitFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferLimit%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferLimit.lex body | throwError "unsupported BufferLimit token"
  let some p := BufferLimit.parse ts | throwError "invalid BufferLimit test syntax"
  return Lean.toExpr (ts,p)
