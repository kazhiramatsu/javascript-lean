import ReplayBasis
import Test262AnnexDateBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open JsProof.Test262

open Lean Meta in
elab "annexDateBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexDateBrand.lexAll body | throwError "unsupported legacy Date brand tokens"
  let some p := AnnexDateBrand.parse ts | throwError "unsupported legacy Date brand script"
  return ShareCommon.shareCommon (toExpr (ts,p))
