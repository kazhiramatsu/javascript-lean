import ReplayBasis
import Test262RegExpTextReplay
import Test262RegExpTextMatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpTextMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTextMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpTextMatch.parse ts | throwError "unsupported Unicode RegExp match script"
  let some hints := RegExpBorrowedText.Replay.hints RegExpTextMatch.step ss |
    throwError "unsupported borrowed RegExp transition"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpTextScan.first a,RegExpTextScan.second a b,ts,ss,hints,a.utf8ByteSize,b.utf8ByteSize)
