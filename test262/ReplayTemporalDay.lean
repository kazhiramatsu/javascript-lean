import ReplayBasis
import Test262TemporalDayFragments
import Test262ReplayFragments
import FlowTemporalDayFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalDaySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDay.lexAll body | throwError "unsupported date token"
  let some p := TemporalDay.parse ts | throwError "unsupported date program"
  let kind := toExpr p.params.kind
  let some parts := TemporalDay.Fragments.chunks p.params.kind body
    | throwError "incomplete date statement"
  let ty := mkConst ``TemporalDay.Fragments.Item
  let reader := mkApp (mkConst ``TemporalDay.Fragments.read) kind
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalDay.Program) program
  let checked ← prove (mkApp2 (mkConst ``TemporalDay.Fragments.assemble) kind items) target
  return ShareCommon.shareCommon <| mkApp5 (mkConst ``TemporalDay.Fragments.Snapshot.mk)
    (toExpr body) kind root program checked
