import ReplayBasis
import Test262RegExpMatchEventsReplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpMatchEventsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpMatchEvents.lexAll body | throwError "unsupported Symbol.match accessors and proxy results script tokens"
  let some invocation := RegExpMatchEvents.parse tokens | throwError "unsupported Symbol.match accessors and proxy results script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpSymbolSplitScan.first a,RegExpSymbolSplitScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

elab "regExpMatchEventSteps%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchEvents.lexAll body | throwError "unsupported event tokens"
  let some p := RegExpMatchEvents.parse ts | throwError "unsupported event program"
  RegExpMatchEvents.Replay.evaluate p
