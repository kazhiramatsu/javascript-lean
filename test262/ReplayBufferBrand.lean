import ReplayBasis
import JModelImmutableBrandFile
import Test262BufferBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bufferBrand%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BufferBrand.lex body | throwError "unsupported BufferBrand token"
  let some p := BufferBrand.parse ts | throwError "invalid BufferBrand test syntax"
  return Lean.toExpr (ts,p)
