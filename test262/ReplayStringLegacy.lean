import ReplayBasis
import Test262StringLegacy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta in
elab "stringLegacy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut level : Array Expr := #[]
  for s in body.splitOn "\n" do
    unless StringLegacy.valid s do
      throwError "unrecognized legacy string assertion at line {level.size+1}"
    let spelling := toExpr s
    let yes := mkConst ``Bool.true
    let ty ← mkEq (mkApp (mkConst ``StringLegacy.valid) spelling) yes
    let proof ← mkAuxLemma [] ty (← mkEqRefl yes)
    level := level.push (mkApp2 (mkConst ``StringLegacy.leaf) spelling (mkConst proof))
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array Expr := #[]
    for i in [:level.size:2] do
      let left := level[i]!
      if i+1 < level.size then
        next := next.push (mkApp2 (mkConst ``StringLegacy.concat) left level[i+1]!)
      else next := next.push left
    level := next
  let some result := level[0]? | throwError "empty input"
  return result
