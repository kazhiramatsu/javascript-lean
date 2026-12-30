import ReplayBasis
import Test262AnnexDateThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open JsProof.Test262

open Lean Meta in
elab "annexDateThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexDateThrow.lexAll body | throwError "unsupported legacy Date throw tokens"
  let some p := AnnexDateThrow.parse ts | throwError "unsupported legacy Date throw script"
  return ShareCommon.shareCommon (toExpr (ts,p))
