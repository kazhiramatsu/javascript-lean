import ReplayBasis
import Test262RegExpTextReplay
import Test262RegExpTextReplace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpTextReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTextReplace.lexAll body | throwError "unsupported token"
  let some ss := RegExpTextReplace.parse ts | throwError "unsupported Unicode RegExp replacement script"
  let some hints := RegExpBorrowedText.Replay.hints RegExpTextReplace.step ss |
    throwError "unsupported borrowed RegExp transition"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpTextScan.first a,RegExpTextScan.second a b,ts,ss,hints,a.utf8ByteSize,b.utf8ByteSize)
