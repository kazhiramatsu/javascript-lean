import ReplayBasis
import Test262RegExpInvalidControl

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpInvalidControlSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpInvalidControl.lexAll body | throwError "unsupported token"
  let some ss := RegExpInvalidControl.parse ts | throwError "unsupported Annex B control escape script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpInvalidControlScan.first a,RegExpInvalidControlScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
