import ReplayBasis
import Test262RegExpFoldMatrix

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
open JsProof.Test262

open Lean Meta in
elab "regExpFoldMatrix%" filename:str : term => do
  let file := filename.getString
  let header ← IO.FS.readFile (file ++ ".header")
  let body ← IO.FS.readFile (file ++ ".body")
  let raw ← IO.FS.readFile (file ++ ".raw")
  unless raw == header ++ body do throwError "header and body do not reproduce raw input"
  let some (gen,entries) := RegExpFoldMatrix.propose body
    | throwError "unsupported folded repetition helper"
  let first := RegExpFoldMatrix.beginning gen
  unless body.startsWith first do throwError "incorrect folded repetition helper"
  let bytes := body.toUTF8
  let mut pos := first.utf8ByteSize
  let xs := entries.toArray
  unless 0 < xs.size && xs.size ≤ 4096 do throwError "invalid number of calls"
  let prove := fun (lhs rhs : Expr) => do
    let t ← mkEq lhs rhs
    let id ← mkAuxLemma [] t (← mkEqRefl rhs)
    pure (mkConst id)
  let row := mkConst ``RegExpFoldMatrix.Row
  let mut level : Array Expr := #[]
  for i in [:xs.size:12] do
    let block := (xs.extract i (i+12)).toList
    let rows := Lean.ShareCommon.shareCommon (toExpr block)
    let count := toExpr block.length
    let segment := RegExpFoldMatrix.lines block
    let stop := pos + segment.utf8ByteSize
    let some actual := String.fromUTF8? (bytes.extract pos stop)
      | throwError "malformed folded repetition slice"
    unless actual == segment do throwError "noncanonical folded repetition call"
    pos := stop
    let value := toExpr actual
    let size ← prove (mkApp2 (mkConst ``List.length [.zero]) row rows) count
    let valid ← prove (mkApp3 (mkConst ``List.all [.zero]) row rows
      (mkConst ``RegExpFoldMatrix.Row.valid)) (toExpr true)
    let spelled ← prove (mkApp (mkConst ``RegExpFoldMatrix.lines) rows) value
    let proof ← mkAuxLemma [] (mkApp2 (mkConst ``RegExpFoldMatrix.Block) count value)
      (mkApp6 (mkConst ``RegExpFoldMatrix.leaf) rows count value size valid spelled)
    level := level.push (mkApp3 (mkConst ``RegExpFoldMatrix.Piece.mk) count value (mkConst proof))
  unless pos == bytes.size do throwError "trailing text after folded repetition calls"
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array Expr := #[]
    for i in [:level.size:2] do
      if i+1 < level.size then
        next := next.push (mkApp2 (mkConst ``RegExpFoldMatrix.pair) level[i]! level[i+1]!)
      else next := next.push level[i]!
    level := next
  let some result := level[0]? | throwError "empty folded repetition helper"
  return mkApp2 (mkConst ``RegExpFoldMatrix.Snapshot.mk) (toExpr gen) result
