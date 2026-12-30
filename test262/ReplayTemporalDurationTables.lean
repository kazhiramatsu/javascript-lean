import ReplayBasis
import Test262TemporalDurationTables
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "durationTablesSnapshot%" mode:str filename:str : term => do
  let helper := mode.getString == "helper"
  let body ← IO.FS.readFile filename.getString
  let some pieces := TemporalDurationTables.chunks body | throwError "unsupported duration table"
  let items := pieces.toList.map Prod.snd
  let some program := TemporalDurationTables.assemble items | throwError "unexpected duration call"
  let ty := mkConst ``TemporalDurationTables.Piece
  let root ← treeWith joinText body ty (mkConst ``TemporalDurationTables.read) pieces
  let p := ShareCommon.shareCommon (toExpr program)
  let parsed ← prove (mkApp (mkConst ``TemporalDurationTables.assemble) (toExpr items))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalDurationTables.Program) p)
  let checked ← prove (mkApp2 (mkConst ``TemporalDurationTables.check) (toExpr helper) p) (toExpr true)
  return ShareCommon.shareCommon <| mkApp6 (mkConst ``TemporalDurationTables.Certificate.mk)
    (toExpr helper) (toExpr body) root p parsed checked
