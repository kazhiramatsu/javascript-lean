import ReplayBasis
import Test262TemporalDurationLimit
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "durationLimitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some pieces := TemporalDurationLimit.chunks body | throwError "unsupported duration table"
  let items := pieces.toList.map Prod.snd
  let some program := TemporalDurationLimit.assemble items | throwError "unexpected duration call"
  let ty := mkConst ``TemporalDurationLimit.Piece
  let root ← treeWith joinText body ty (mkConst ``TemporalDurationLimit.read) pieces
  let p := ShareCommon.shareCommon (toExpr program)
  let parsed ← prove (mkApp (mkConst ``TemporalDurationLimit.assemble) (toExpr items))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalDurationLimit.Program) p)
  let checked ← prove (mkApp (mkConst ``TemporalDurationLimit.check) p) (toExpr true)
  return ShareCommon.shareCommon <| mkApp5 (mkConst ``TemporalDurationLimit.Certificate.mk)
    (toExpr body) root p parsed checked
