import Test262IteratorFragments
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.AppBuilder
import Lean.Util.ShareCommon

/-! Build a balanced tree of kernel-checked source fragments. Each
reader equality and each source concatenation is checked separately. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReplayFragments
open Lean Meta

def prove (lhs rhs : Expr) : MetaM Expr := do
  let ty ← mkEq lhs rhs
  let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
  return mkConst name

/-- Check the full literal at a large internal edge without first reducing
UTF-8 byte append on the whole left subtree. Both inputs and the concatenation
are converted back to the original strings by the kernel. -/
theorem spelling (a b s : String) (x y : List Char) (l : String.ofList x = a)
    (r : String.ofList y = b) (h : String.ofList (x ++ y) = s) : IteratorFragments.concat a b = s := by
  rw [String.ofList_append,l,r] at h
  exact h

def joinText (a b : String) : MetaM Expr := do
  let out := toExpr (a ++ b)
  let concat := mkApp2 (mkConst ``IteratorFragments.concat) (toExpr a) (toExpr b)
  if a.utf8ByteSize + b.utf8ByteSize ≤ 1800 then return ← prove concat out
  let x := ShareCommon.shareCommon <| toExpr a.toList
  let y := ShareCommon.shareCommon <| toExpr b.toList
  let both := mkApp3 (mkConst ``List.append [.zero]) (mkConst ``Char) x y
  let chars := mkConst ``String.ofList
  let l ← prove (mkApp chars x) (toExpr a)
  let r ← prove (mkApp chars y) (toExpr b)
  let h ← prove (mkApp chars both) out
  let eq := mkAppN (mkConst ``spelling) #[toExpr a,toExpr b,out,x,y,l,r,h]
  let prop ← mkEq concat out
  let name ← mkAuxLemma [] prop eq
  return mkConst name

def treeWith {α : Type} [ToExpr α] (edgeProof : String → String → MetaM Expr)
    (body : String) (ty read : Expr)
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
        let edge ← edgeProof a b
        let branch := mkAppN (mkConst ``IteratorFragments.pair)
          #[ty,read,toExpr (i == 0),toExpr a,toExpr b,toExpr s,left,right,edge]
        next := next.push (s,branch)
      else
        next := next.push (a,left)
    level := next
  let some (s,root) := level[0]? | throwError "empty fragment list"
  unless s == body do throwError "fragment source boundary"
  return root

def tree {α : Type} [ToExpr α] (body : String) (ty read : Expr)
    (parts : Array (String × α)) : MetaM Expr :=
  treeWith (fun a b =>
    prove (mkApp2 (mkConst ``IteratorFragments.concat) (toExpr a) (toExpr b)) (toExpr (a ++ b)))
    body ty read parts

end JsProof.Test262.ReplayFragments
