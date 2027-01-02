import ReplayBasis
import Test262RegExpCharacterClasses
import FlowClassRegExpCharacterFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpCharacterClassesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpCharacterClasses.lexAll body | throwError "unsupported class escapes over inclusive ranges script tokens"
  let some invocation := RegExpCharacterClasses.parse tokens | throwError "unsupported class escapes over inclusive ranges script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
