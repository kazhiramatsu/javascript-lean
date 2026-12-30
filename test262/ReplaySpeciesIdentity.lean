import ReplayBasis
import Test262SpeciesIdentity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "speciesIdentitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := SpeciesIdentity.lexAll body | throwError "unsupported species inheritance and accessor names script tokens"
  let some invocation := SpeciesIdentity.parse tokens | throwError "unsupported species inheritance and accessor names script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
