import ReplayBasis
import Test262EmojiSets

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
open JsProof.Test262 JsProof.RegExp.Emoji

-- Read each original positive fragment independently. The kernel checks
-- spelling, size and membership locally and assembles a balanced proof.
-- Fail on any discrepancy in header, body or raw source before reification.
-- The host also checks the full source echoed from the theorem's input.
open Lean Meta in
elab "emojiSetsSnapshot%" edition:str filename:str : term => do
  let e ← match edition.getString with
    | "16" => pure Edition.v16
    | "17" => pure Edition.v17
    | _ => throwError "unknown Unicode edition"
  let file := filename.getString
  let header ← IO.FS.readFile (file ++ ".header")
  let body ← IO.FS.readFile (file ++ ".body")
  let raw ← IO.FS.readFile (file ++ ".raw")
  unless raw == header ++ body do throwError "header/body split mismatch"
  let some s := EmojiSets.propose body | throwError "unsupported property-of-strings script"
  let bytes := body.toUTF8
  let head := EmojiSets.start s.category
  unless body.startsWith head do throwError "property prefix mismatch"
  let mut pos := head.utf8ByteSize
  let xs := s.positive.toArray
  unless 0 < xs.size && xs.size ≤ 4096 do throwError "property list size out of bounds"
  let prove := fun (lhs rhs : Expr) => do
    let t ← mkEq lhs rhs
    let cert ← mkAuxLemma [] t (← mkEqRefl rhs)
    pure (mkConst cert)
  let ev := toExpr e
  let kind := toExpr s.category
  let mut level : Array Expr := #[]
  for i in [:xs.size:24] do
    let block := (xs.extract i (i+24)).toList
    let first := toExpr (i == 0)
    let rows := Lean.ShareCommon.shareCommon (toExpr block)
    let count := toExpr block.length
    let segment := JsProof.RegExp.Property.Spelling.part EmojiSets.literal (i == 0) block
    let stop := pos + segment.utf8ByteSize
    let some actual := String.fromUTF8? (bytes.extract pos stop)
      | throwError "invalid property string block"
    unless actual == segment do throwError "noncanonical property string block"
    pos := stop
    let value := toExpr actual
    let size ← prove (mkApp2 (mkConst ``List.length [.zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) rows) count
    let valid ← prove (mkApp3 (mkConst ``EmojiSets.positives) ev kind rows) (toExpr true)
    let spelled ← prove (mkApp4 (mkConst ``JsProof.RegExp.Property.Spelling.part [.zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (mkConst ``EmojiSets.literal) first rows) value
    let piece := mkAppN (mkConst ``EmojiSets.leaf)
      #[ev,kind,first,rows,count,value,size,valid,spelled]
    let proof ← mkAuxLemma [] (mkApp5 (mkConst ``EmojiSets.Block) ev kind first count value)
      (mkApp4 (mkConst ``EmojiSets.Piece.valid) ev kind first piece)
    level := level.push (mkApp6 (mkConst ``EmojiSets.Piece.mk)
      ev kind first count value (mkConst proof))
  unless bytes.extract pos bytes.size == (EmojiSets.ending s.negative).toUTF8 do
    throwError "property suffix mismatch"
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array Expr := #[]
    for i in [:level.size:2] do
      if i+1 < level.size then
        next := next.push (mkApp5 (mkConst ``EmojiSets.pair) ev kind (toExpr (i == 0))
          level[i]! level[i+1]!)
      else next := next.push level[i]!
    level := next
  let some assembled := level[0]? | throwError "empty property list"
  return mkApp4 (mkConst ``EmojiSets.Snapshot.mk) ev kind assembled (toExpr s.negative)
