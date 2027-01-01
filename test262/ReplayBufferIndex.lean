import ReplayBasis
import Test262BufferIndex
import FlowBufferIndexFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferIndex%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferIndex.lex body | throwError "unsupported BufferIndex token"
  let some p := BufferIndex.parse ts | throwError "invalid BufferIndex test syntax"
  return Lean.toExpr (ts,p)
