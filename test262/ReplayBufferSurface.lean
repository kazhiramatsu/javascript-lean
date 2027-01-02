import ReplayBasis
import JModelImmutableSurfaceFile
import Test262BufferSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferSurface%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferSurface.lex body | throwError "unsupported BufferSurface token"
  let some p := BufferSurface.parse ts | throwError "invalid BufferSurface test syntax"
  return Lean.toExpr (ts,p)
