import ReplayBasis
import Test262BufferMeta
import FlowBufferMetaFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferMeta%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferMeta.lex body | throwError "unsupported BufferMeta token"
  let some p := BufferMeta.parse ts | throwError "invalid BufferMeta test syntax"
  return Lean.toExpr (ts,p)
