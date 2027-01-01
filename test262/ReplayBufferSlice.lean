import ReplayBasis
import Test262BufferSlice
import FlowBufferSliceFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferSlice%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferSlice.lex body | throwError "unsupported BufferSlice token"
  let some p := BufferSlice.parse ts | throwError "invalid BufferSlice test syntax"
  return Lean.toExpr (ts,p)
