import ReplayBasis
import Test262TemporalRows
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalRowsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ctx := TemporalMove.context body | throwError "missing calendar system or factory"
  let some parts := TemporalRows.chunks ctx body | throwError "invalid date arithmetic source"
  let xs := parts.toList.map Prod.snd
  let ty := mkConst ``TemporalRows.Action
  let stTy := mkConst ``TemporalMove.Store
  let c := toExpr ctx
  let reader := mkApp (mkConst ``TemporalRows.read) c
  let root ← treeWith joinText body ty reader parts
  let separate ← prove (mkApp (mkConst ``TemporalRows.separated) (toExpr xs)) (toExpr true)
  let mut st : TemporalMove.Store := {}
  let first := toExpr st
  let mut pre := first
  let mut trace : Option (Expr × Expr) := none
  -- A single loop can perform more calls than eight plain statements.
  -- Keep its transition independent of the surrounding declarations.
  let mut i := 0
  while i < parts.size do
    let mut endAt := i + 1
    if let some (_, .plain _) := parts[i]? then
      for j in [i+1:min (i+8) parts.size] do
        let some (_, .plain _) := parts[j]? | break
        endAt := j + 1
    let rows := (parts.extract i endAt).toList.map Prod.snd
    let some out := TemporalRows.run ctx st rows | throwError "invalid date arithmetic in group at {i}"
    let block := toExpr rows
    let after := ShareCommon.shareCommon (toExpr out)
    let call := mkApp3 (mkConst ``TemporalRows.run) c pre block
    let result := mkApp2 (mkConst ``Option.some [.zero]) stTy after
    let ok ← prove call result
    let seg := mkApp5 (mkConst ``TemporalRows.Staged.Segment.mk) c pre block after ok
    match trace with
    | none => trace := some (block,seg)
    | some (prior,proof) =>
      let link := mkAppN (mkConst ``TemporalRows.Staged.join)
        #[c,first,pre,after,prior,block,proof,seg]
      let all := mkApp3 (mkConst ``List.append [.zero]) ty prior block
      trace := some (all,link)
    st := out
    pre := after
    i := endAt
  let some (_,merged) := trace | throwError "empty calendar arithmetic"
  let tested ← prove (mkApp (mkConst ``TemporalMove.Store.tested) pre) (toExpr true)
  let accepted := mkApp6 (mkConst ``TemporalRows.Staged.finish) c (toExpr xs) pre separate merged tested
  return ShareCommon.shareCommon <| mkApp4 (mkConst ``TemporalRows.Staged.Certificate.mk)
    (toExpr body) c root accepted
