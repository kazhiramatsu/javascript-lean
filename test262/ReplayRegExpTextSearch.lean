import ReplayBasis
import Test262RegExpTextSearch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpTextSearchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTextSearch.lexAll body | throwError "unsupported token"
  let some ss := RegExpTextSearch.parse ts | throwError "unsupported Unicode RegExp search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpTextScan.first a,RegExpTextScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
