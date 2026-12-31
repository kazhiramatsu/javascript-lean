import ReplayBasis
import Test262IntlZoneCase

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262 JsProof.Values

open Lean Meta in
elab "intlZoneCaseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some p := IntlZoneCase.splitRows body | throwError "unsupported intlZoneCase layout"
  let cells := p.cells.toArray
  let mut level : Array Expr := #[]
  for i in [:cells.size:8] do
    let cs := (cells.extract i (i+8)).toList
    let literal := toExpr cs
    let target ← mkAppM ``List.all #[literal,mkConst ``IntlZoneCase.Cell.safe]
    let yes := mkConst ``Bool.true
    let name ← mkAuxLemma [] (← mkEq target yes) (← mkEqRefl yes)
    level := level.push (mkApp2 (mkConst ``IntlZoneCase.leaf) literal (mkConst name))
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut subtrees : Array Expr := #[]
    for i in [:level.size:2] do
      let left := level[i]!
      if i+1 < level.size then
        subtrees := subtrees.push (mkApp2 (mkConst ``IntlZoneCase.join) left level[i+1]!)
      else
        subtrees := subtrees.push left
    level := subtrees
  let some tree := level[0]? | throwError "empty intlZoneCase rows"
  return mkApp4 (mkConst ``IntlZoneCase.Source.mk) (toExpr p.opening)
    tree (toExpr p.last) (toExpr p.ending)
