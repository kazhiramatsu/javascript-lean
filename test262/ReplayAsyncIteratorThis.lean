import ReplayBasis
import Test262ReplayFragments
import Test262AsyncIteratorThis
import FlowAsyncIteratorThisFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta AsyncIteratorThis ReplayFragments in
elab "asyncIteratorThisSnapshot%" mode:num filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let strictMode := toExpr (mode.getNat != 0)
  let some parts := chunks body | throwError "invalid asyncIteratorThis fragment"
  let some p := assemble (parts.toList.map Prod.snd) | throwError "unsupported asyncIteratorThis script"
  let ty := mkConst ``AsyncIteratorThis.Item
  let reader := mkConst ``AsyncIteratorThis.read
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := toExpr p
  let loopTy := mkConst ``AsyncIteratorThis.Loop
  let listTy := mkApp (mkConst ``List [.zero]) loopTy
  let target := mkApp2 (mkConst ``Option.some [.zero]) listTy program
  let checked ← prove (mkApp (mkConst ``AsyncIteratorThis.assemble) items) target
  let snapshot := mkApp4 (mkConst ``AsyncIteratorThis.Snapshot.mk) (toExpr body) root program checked
  let mut ran := mkApp (mkConst ``AsyncIteratorThis.start) strictMode
  let mut tail := toExpr ([] : List AsyncIteratorThis.Loop)
  for c in p.reverse do
    let hit ← prove (mkApp2 (mkConst ``AsyncIteratorThis.Loop.passed) strictMode (toExpr c)) (toExpr true)
    ran := mkApp5 (mkConst ``AsyncIteratorThis.more) strictMode (toExpr c) tail hit ran
    tail := mkApp3 (mkConst ``List.cons [.zero]) loopTy (toExpr c) tail
  return mkApp4 (mkConst ``AsyncIteratorThis.Certificate.mk) (toExpr body) strictMode snapshot ran
