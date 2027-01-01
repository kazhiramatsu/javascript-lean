import ReplayBasis
import Test262TemporalWrap
import Test262ReplayFragments
import FlowTemporalWrapFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalWrapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ctx := TemporalDistance.context body | throwError "missing calendar system or factory"
  let some parts := TemporalWrap.chunks ctx body | throwError "invalid month-end block"
  let xs := parts.toList.map Prod.snd
  let ty := mkConst ``TemporalWrap.Part

  let c := toExpr ctx
  let reader := mkApp (mkConst ``TemporalWrap.read) c
  let root ← treeWith joinText body ty reader parts
  let some p := TemporalWrap.assemble xs | throwError "missing month-end blocks"
  let pr := ShareCommon.shareCommon (toExpr p)
  let programType ← inferType pr
  let assembly ← prove (mkApp (mkConst ``TemporalWrap.assemble) (toExpr xs))
    (mkApp2 (mkConst ``Option.some [.zero]) programType pr)
  let opt := toExpr p.1
  let block := mkConst ``TemporalWrap.Block
  let empty := mkApp2 (mkConst ``List.isEmpty [.zero]) block (toExpr p.2)
  let nonempty ← prove (mkApp (mkConst ``Bool.not) empty) (toExpr true)
  let check := mkApp2 (mkConst ``TemporalWrap.Staged.accepted) c opt
  let mut output : Option (Expr × Expr) := none
  for q in p.2 do
    let part := ShareCommon.shareCommon (toExpr [q])
    let checked ← prove (mkApp check part) (toExpr true)
    match output with
    | none => output := some (part,checked)
    | some (prior,proof) =>
      let both := mkApp6 (mkConst ``TemporalWrap.Staged.append) c opt prior part proof checked
      let all := mkApp3 (mkConst ``List.append [.zero]) block prior part
      output := some (all,both)
  let some (_,ok) := output | throwError "no month-end calls"
  let accepted := mkApp4 (mkConst ``TemporalWrap.Staged.finish) c pr nonempty ok
  return ShareCommon.shareCommon <| mkApp6 (mkConst ``TemporalWrap.Staged.Certificate.mk)
    (toExpr body) c root pr assembly accepted
