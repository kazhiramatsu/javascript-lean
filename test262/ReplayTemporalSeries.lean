import ReplayBasis
import Test262TemporalSeriesFragments
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalSeriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some (parts,p) := TemporalSeries.Fragments.propose body
    | throwError "unsupported calendar iteration"
  let kind := toExpr p.params.kind
  let ty := mkConst ``TemporalSeries.Fragments.Item
  let reader := mkApp (mkConst ``TemporalSeries.Fragments.read) kind
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalSeries.Program) program
  let checked ← prove (mkApp2 (mkConst ``TemporalSeries.Fragments.assemble) kind items) target
  return ShareCommon.shareCommon <| mkApp5 (mkConst ``TemporalSeries.Fragments.Snapshot.mk)
    (toExpr body) kind root program checked
