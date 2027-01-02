import ReplayBasis
import Test262TypedSetOffset
import FlowTypedSetOffsetFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

namespace TypedSetOffsetFragments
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

end TypedSetOffsetFragments

open Lean Meta TypedSetOffsetFragments in
elab "typedSetOffsetSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedSetOffset.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedSetOffset.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedSetOffset statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedSetOffset.read raw | throwError "incomplete typedSetOffset tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedSetOffset.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedSetOffset layout"
  let ty := mkConst ``TypedSetOffset.Piece
  let reader := mkConst ``TypedSetOffset.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedSetOffset.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedSetOffset.grouped) items) target
  let base ← prove (mkApp (mkConst ``TypedSetOffset.base) program) (toExpr true)
  let k := toExpr p.kind
  let s := toExpr p.how
  let mut proof := mkApp2 (mkConst ``TypedSetOffset.Staged.done) k s
  let mut tail : List TypedSetOffset.Row := []
  for row in p.rows.reverse do
    let data := toExpr row
    let ok ← prove (mkApp3 (mkConst ``TypedSetOffset.checkRow) k s data) (toExpr true)
    proof := mkAppN (mkConst ``TypedSetOffset.Staged.add) #[k,s,data,toExpr tail,ok,proof]
    tail := row :: tail
  let tested := mkApp3 (mkConst ``TypedSetOffset.Staged.closed) program base proof
  return mkApp5 (mkConst ``TypedSetOffset.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
