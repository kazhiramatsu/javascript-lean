import ReplayBasis
import Test262RegExpNewMatcher

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpNewMatcherSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNewMatcher.lexAll body | throwError "unsupported token"
  let some ss := RegExpNewMatcher.parse ts | throwError "unsupported RegExp matchAll fallback script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
