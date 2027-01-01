import ReplayBasis
import Test262TemporalBoundaryFragments
import Test262ReplayFragments
import FlowTemporalBoundaryFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalBoundarySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := TemporalBoundary.Fragments.chunks body
    | throwError "invalid calendar boundary token"
  let some p := TemporalBoundary.Fragments.assemble (parts.toList.map Prod.snd)
    | throwError "invalid calendar boundary program"
  let ty := mkConst ``TemporalBoundary.Tokens
  let reader := mkConst ``TemporalBoundary.Fragments.read
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalBoundary.Program) program
  let parsed ← prove (mkApp (mkConst ``TemporalBoundary.Fragments.assemble) items) target
  let snap := mkApp4 (mkConst ``TemporalBoundary.Fragments.Snapshot.mk)
    (toExpr body) root program parsed
  let shape ← prove (mkApp (mkConst ``TemporalBoundary.shape) program) (toExpr true)
  let durations ← prove (mkApp (mkConst ``TemporalBoundary.checkDurations) program) (toExpr true)
  let dates ← prove (mkApp (mkConst ``TemporalBoundary.checkDates) program) (toExpr true)
  let mut rows := mkApp (mkConst ``TemporalBoundary.Fragments.nil) program
  let mut tail : List (String × JsProof.Objects.Temporal.Civil.Shift.Amount) := []
  for item in p.durations.reverse do
    let good ← prove (mkApp2 (mkConst ``TemporalBoundary.checkRow) program (toExpr item.2)) (toExpr true)
    rows := mkApp5 (mkConst ``TemporalBoundary.Fragments.cons)
      program (toExpr item) (toExpr tail) good rows
    tail := item :: tail
  let accepted := mkApp5 (mkConst ``TemporalBoundary.Fragments.complete)
    program shape durations dates rows
  return ShareCommon.shareCommon <| mkApp3 (mkConst ``TemporalBoundary.Fragments.Certificate.mk)
    (toExpr body) snap accepted
