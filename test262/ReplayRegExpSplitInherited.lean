import ReplayBasis
import Test262RegExpSplitInherited

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpSplitInheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSplitInherited.lexAll body | throwError "unsupported an inherited flags getter and its replacement script tokens"
  let some invocation := RegExpSplitInherited.parse tokens | throwError "unsupported an inherited flags getter and its replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

elab "regExpSplitInheritedCut%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSplitInherited.lexAll body | throwError "unexpected flags tokens"
  let some p := RegExpSplitInherited.parse tokens | throwError "unexpected flags source"
  let some t := RegExpSplitInherited.ticket p | throwError "failed first split"
  return Lean.ShareCommon.shareCommon (Lean.toExpr t)
