import ReplayBasis
import Test262TemporalMoveStaged
import Test262ReplayFragments
import FlowTemporalMoveFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalMoveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ctx := TemporalMove.context body true | throwError "missing calendar system or factory"
  let some parts := TemporalMove.chunks ctx body | throwError "invalid date arithmetic source"
  let xs := parts.toList.map Prod.snd
  let ty := mkConst ``TemporalMove.Statement
  let stTy := mkConst ``TemporalMove.Store
  let c := toExpr ctx
  let reader := mkApp (mkConst ``TemporalMove.read) c
  let root ← treeWith joinText body ty reader parts
  let separate ← prove (mkApp (mkConst ``TemporalMove.separated) (toExpr xs)) (toExpr true)
  let mut st : TemporalMove.Store := {}
  let first := toExpr st
  let mut pre := first
  let mut trace : Option (Expr × Expr) := none
  for i in [:parts.size:8] do
    let rows := (parts.extract i (i+8)).toList.map Prod.snd
    let some out := TemporalMove.run ctx st rows | throwError "invalid date arithmetic in group at {i}"
    let block := toExpr rows
    let after := ShareCommon.shareCommon (toExpr out)
    let call := mkApp3 (mkConst ``TemporalMove.run) c pre block
    let result := mkApp2 (mkConst ``Option.some [.zero]) stTy after
    let ok ← prove call result
    let seg := mkApp5 (mkConst ``TemporalMove.Staged.Segment.mk) c pre block after ok
    match trace with
    | none => trace := some (block,seg)
    | some (prior,proof) =>
      let link := mkAppN (mkConst ``TemporalMove.Staged.join)
        #[c,first,pre,after,prior,block,proof,seg]
      let all := mkApp3 (mkConst ``List.append [.zero]) ty prior block
      trace := some (all,link)
    st := out
    pre := after
  let some (_,merged) := trace | throwError "empty calendar arithmetic"
  let tested ← prove (mkApp (mkConst ``TemporalMove.Store.tested) pre) (toExpr true)
  let accepted := mkApp6 (mkConst ``TemporalMove.Staged.finish) c (toExpr xs) pre separate merged tested
  return ShareCommon.shareCommon <| mkApp4 (mkConst ``TemporalMove.Staged.Certificate.mk)
    (toExpr body) c root accepted
