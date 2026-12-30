import ReplayBasis
import Test262IntlCatalogEra

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlCatalogEraSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCatalogEra.lexAll body | throwError "unsupported intlCatalogEra token"
  let some p := IntlCatalogEra.parse ts | throwError "unsupported intlCatalogEra script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
