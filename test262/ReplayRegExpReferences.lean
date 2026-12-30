import ReplayBasis
import Test262RegExpReferences

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpReferencesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpReferences.lexAll body | throwError "unsupported group references, destructuring and capture comparisons script tokens"
  let some invocation := RegExpReferences.parse tokens | throwError "unsupported group references, destructuring and capture comparisons script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
