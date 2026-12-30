import ReplayBasis
import Test262ReplayFragments
import Test262RegExpDuckApply

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "regExpDuckApplySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpDuckApply.chunks body | throwError "unsupported duck apply production"
  let ty := mkConst ``RegExpDuckApply.Item
  let reader := mkConst ``RegExpDuckApply.line
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let some p := RegExpDuckApply.produced (parts.toList.map Prod.snd) |
    throwError "malformed duck apply layout"
  let program := ShareCommon.shareCommon (toExpr p)
  let assembled ← prove (mkApp (mkConst ``RegExpDuckApply.produced) rows)
    (← mkAppM ``Option.some #[program])
  let snapshot := mkApp6 (mkConst ``RegExpDuckApply.Snapshot.mk) (toExpr body) root rows same program assembled
  let side := ShareCommon.shareCommon (toExpr p.side)
  let mut tail := toExpr ([] : List RegExpExecMatrix.Row)
  let mut checked := mkApp (mkConst ``RegExpDuckApply.empty) side
  for row in p.rows.reverse do
    let r := ShareCommon.shareCommon (toExpr row)
    let mut group := #[side,r,tail]
    for m in [RegExpDuckApply.Method.matching,.replacing] do
      for d in [false,true] do
        let mut calls := #[side,toExpr m,toExpr d,r]
        for q in [RegExpDuckApply.Scenario.basic,.fixed,.changing p.side] do
          let one ← prove (mkApp4 (mkConst ``RegExpDuckApply.accepts)
            (toExpr m) (toExpr d) (toExpr q) r) (toExpr true)
          calls := calls.push one
        group := group.push (mkAppN (mkConst ``RegExpDuckApply.one) calls)
    checked := mkAppN (mkConst ``RegExpDuckApply.step) (group.push checked)
    tail ← mkAppM ``List.cons #[r,tail]
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpDuckApply.Certificate.mk)
    (toExpr body) snapshot checked)
