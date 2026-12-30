import ReplayBasis
import Test262RegExpPrototypeForeign

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpPrototypeForeignSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpPrototypeForeign.lexAll body | throwError "unsupported RegExp prototype across realms script tokens"
  let some invocation := RegExpPrototypeForeign.parse tokens | throwError "unsupported RegExp prototype across realms script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,TypedArrayConversionScan.first a,TypedArrayConversionScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
