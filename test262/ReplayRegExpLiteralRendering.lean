import ReplayBasis
import Test262RegExpLiteralRendering

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

-- This proposal crosses the same independent kernel checks as the
-- ordinary positive assertion fragment.
elab "regExpLiteralRenderingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLiteralRendering.lexAll body | throwError "unsupported token"
  let some ss := RegExpLiteralRendering.parse ts | throwError "unsupported RegExp literal source comparison script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpLiteralRenderingScan.first a,RegExpLiteralRenderingScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
