import ReplayBasis
import Test262TypedDefineSeries
import FlowTypedDefineSeriesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

namespace TypedDefineReplayFragments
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

end TypedDefineReplayFragments

open Lean Meta TypedDefineSeries TypedDefineReplayFragments in
elab "typedDefineSeriesSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := readPiece raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := readPiece last |
    throwError "incomplete typed view command after {parts.size} productions"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "invalid typed view layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``readPiece
  let sourceTerm := toExpr source
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) sourceTerm root
  let program := Lean.ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedDefineSeries.Program) program
  let parse ← prove (mkApp (mkConst ``TypedDefineSeries.grouped) items) target
  let done ← prove (mkApp (mkConst ``TypedDefineSeries.check) program) (toExpr true)
  return mkApp5 (mkConst ``TypedDefineSeries.Certificate.mk) sourceTerm root program parse done
