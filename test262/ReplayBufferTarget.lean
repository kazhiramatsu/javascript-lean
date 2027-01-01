import ReplayBasis
import Test262BufferTarget
import FlowBufferTargetFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferTarget%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferTarget.lex body | throwError "unsupported BufferTarget token"
  let some p := BufferTarget.parse ts | throwError "invalid BufferTarget test syntax"
  return Lean.toExpr (ts,p)
