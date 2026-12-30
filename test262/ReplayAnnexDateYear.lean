import ReplayBasis
import Test262AnnexDateYear

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open JsProof.Test262

open Lean Meta in
elab "annexDateYearSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexDateYear.lexAll body | throwError "unsupported legacy calendar tokens"
  let some p := AnnexDateYear.parse ts | throwError "unsupported legacy calendar script"
  return ShareCommon.shareCommon (toExpr (ts,p))
