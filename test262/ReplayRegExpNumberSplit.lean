import ReplayBasis
import Test262RegExpNumberSplit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpNumberSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNumberSplit.lexAll body | throwError "unsupported token"
  let some ss := RegExpNumberSplit.parse ts | throwError "unsupported borrowed Number split script"
  let some c := RegExpNumberSplit.format ss | throwError "unsupported numeric conversion"
  let some ms := RegExpNumberSplit.propose ss c 5 | throwError "unsupported split replay"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,c,ms,a.utf8ByteSize,b.utf8ByteSize)
