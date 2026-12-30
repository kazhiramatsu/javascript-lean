import ReplayBasis
import Test262AnnexDateHook

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open JsProof.Test262

open Lean Meta in
elab "annexDateHookSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexDateHook.lexAll body | throwError "unsupported legacy Date mutation tokens"
  let some p := AnnexDateHook.parse ts | throwError "unsupported legacy Date mutation script"
  return ShareCommon.shareCommon (toExpr (ts,p))
