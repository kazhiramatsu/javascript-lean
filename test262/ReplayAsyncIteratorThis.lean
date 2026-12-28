import ReplayBasis
import Test262AsyncIteratorThis

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

namespace AsyncThisFragments
open Lean Meta JsProof.Test262.IteratorFragments

def prove (lhs rhs : Expr) : MetaM Expr := do
  let ty ← mkEq lhs rhs
  let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
  return mkConst name

def tree {α : Type} [ToExpr α] (body : String) (ty read : Expr)
    (parts : Array (String × α)) : MetaM Expr := do
  let mut level : Array (String × Expr) := #[]
  for (text,x) in parts do
    let literal := toExpr text
    let item := toExpr x
    let target := mkApp2 (mkConst ``Option.some [.zero]) ty item
    let checked ← prove (mkApp read literal) target
    let initial := level.isEmpty
    let raw := IteratorFragments.start initial text
    let edge ← prove (mkApp2 (mkConst ``IteratorFragments.start) (toExpr initial) literal) (toExpr raw)
    let leaf := mkAppN (mkConst ``IteratorFragments.single)
      #[ty,read,toExpr initial,toExpr raw,literal,item,checked,edge]
    level := level.push (raw,leaf)
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array (String × Expr) := #[]
    for i in [:level.size:2] do
      let (a,left) := level[i]!
      if i+1 < level.size then
        let (b,right) := level[i+1]!
        let s := a ++ b
        let edge ← prove (mkApp2 (mkConst ``IteratorFragments.concat) (toExpr a) (toExpr b)) (toExpr s)
        let branch := mkAppN (mkConst ``IteratorFragments.pair)
          #[ty,read,toExpr (i == 0),toExpr a,toExpr b,toExpr s,left,right,edge]
        next := next.push (s,branch)
      else
        next := next.push (a,left)
    level := next
  let some (s,root) := level[0]? | throwError "empty fragment list"
  unless s == body do throwError "fragment source boundary"
  return root

end AsyncThisFragments

open Lean Meta AsyncIteratorThis AsyncThisFragments in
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
