import ReplayBasis
import Test262AnnexDateObject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open JsProof.Test262

open Lean Meta in
elab "annexDateObjectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexDateObject.lexAll body | throwError "unsupported Annex date parse tokens"
  let some p := AnnexDateObject.parse ts | throwError "unsupported Annex date parse script"
  return ShareCommon.shareCommon (toExpr (ts,p))
