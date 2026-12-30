import ReplayBasis
import Test262AnnexAlias

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open JsProof.Test262

open Lean Meta in
elab "annexAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexAlias.lexAll body | throwError "unsupported Annex B alias tokens"
  let some p := AnnexAlias.parse ts | throwError "unsupported Annex B alias script"
  return ShareCommon.shareCommon (toExpr (ts,p))
