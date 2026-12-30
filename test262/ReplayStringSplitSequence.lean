import ReplayBasis
import Test262StringSplitSequence

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringSplitSequenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringSplitSequence.lexAll body | throwError "unsupported conversion effects followed by RegExp split script tokens"
  let some invocation := StringSplitSequence.parse tokens | throwError "unsupported conversion effects followed by RegExp split script"
  let (a,b) := ArrayScan.chunks body
  let some base := StringSplitSequence.beginScript invocation.first |
    throwError "split callback or initial observation failed"
  if invocation.rest.length > 7 then throwError "too many split comparisons"
  let some obj := base.node RegExpIterator.globalId | throwError "missing initialized global"
  let snapshot := StringSplitSequence.Prefix.mk obj (base.nodes.drop RegExpTextSeparator.initial.nodes.length)
  let mut cursor := base
  let schedule : Array Nat := #[0,0,0,1,0,0,8]
  let mut traces : Array (List RegExpNumberSplit.Mark) := #[]
  let mut deltas : Array WorldReplay.Delta := #[]
  for j in [:7] do
    let some next := StringSplitSequence.run cursor ((invocation.rest.drop j).take 1) |
      throwError "split comparison failed at index {j}"
    let amount := schedule[j]?.getD 0
    let entry : StringSplitSequence.Window.Task := ⟨cursor,(invocation.rest.drop j).take 1,next⟩
    if amount = 0 then traces := traces.push []
    else if let some (_,x) := StringSplitSequence.Window.focus entry then
      let some ms := RegExpNumberSplit.trace x amount x.first |
        throwError "failed to obtain split cursor"
      traces := traces.push ms
    else traces := traces.push []
    deltas := deltas.push ⟨next.nodes.drop cursor.nodes.length⟩
    cursor := next
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,tokens,invocation,
     (a.utf8ByteSize,b.utf8ByteSize),snapshot,deltas.toList,traces.toList))
