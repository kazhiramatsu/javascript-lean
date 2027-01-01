import ReplayBasis
import Test262TemporalMatrix
import Test262ReplayFragments
import FlowTemporalMatrixFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalMatrixSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ctx := TemporalDistance.context body | throwError "missing calendar system or factory"
  let some parts := TemporalMatrix.chunks ctx body | throwError "invalid calendar difference source"
  let xs := parts.toList.map Prod.snd
  let ty := mkConst ``TemporalMatrix.Part
  let stTy := mkConst ``TemporalMove.Store
  let c := toExpr ctx
  let reader := mkApp (mkConst ``TemporalMatrix.read) c
  let root ← treeWith joinText body ty reader parts
  let some p := TemporalMatrix.assemble xs | throwError "unassembled calendar table"
  let pr := ShareCommon.shareCommon (toExpr p)
  let assembly ← prove (mkApp (mkConst ``TemporalMatrix.assemble) (toExpr xs))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalMatrix.Program) pr)
  let ready ← prove (mkApp (mkConst ``TemporalMatrix.ready) pr) (toExpr true)
  let stmt := mkConst ``TemporalMove.Statement
  let decl := p.declarations.toArray
  let mut st : TemporalMove.Store := {}
  let first := toExpr st
  let mut pre := first
  let mut trace : Option (Expr × Expr) := none
  let mut i := 0
  while i < decl.size do
    let rows := (decl.extract i (i+6)).toList
    let some out := TemporalMove.run ctx st rows | throwError "invalid calendar difference in group at {i}"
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
      let all := mkApp3 (mkConst ``List.append [.zero]) stmt prior block
      trace := some (all,link)
    st := out
    pre := after
    i := i+6
  let some (_,merged) := trace | throwError "empty calendar table"
  let cases := p.entries.toArray
  let check := mkApp2 (mkConst ``TemporalMatrix.Staged.validRows) c pre
  let mut output : Option (Expr × Expr) := none
  let row := mkConst ``TemporalMatrix.Row
  let mut j := 0
  while j < cases.size do
    let part := ShareCommon.shareCommon (toExpr (cases.extract j (j+1)).toList)
    let checked ← prove (mkApp check part) (toExpr true)
    match output with
    | none => output := some (part,checked)
    | some (prior,proof) =>
      let both := mkApp6 (mkConst ``TemporalMatrix.Staged.append) c pre prior part proof checked
      let all := mkApp3 (mkConst ``List.append [.zero]) row prior part
      output := some (all,both)
    j := j+1
  let some (_,ok) := output | throwError "no rows in calendar table"
  let accepted := mkApp6 (mkConst ``TemporalMatrix.Staged.finish) c pr pre ready merged ok
  return ShareCommon.shareCommon <| mkApp6 (mkConst ``TemporalMatrix.Staged.Certificate.mk)
    (toExpr body) c root pr assembly accepted
