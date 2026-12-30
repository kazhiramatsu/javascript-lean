import ReplayBasis
import Test262EmojiSets

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
open JsProof.Test262 JsProof.RegExp.Emoji

-- Produce proof terms for small independent blocks, then join the
-- certified values as a balanced tree. The full body is compared once.
open Lean Meta in
elab "emojiSetsSnapshot%" edition:str filename:str : term => do
  let e ← match edition.getString with
    | "16" => pure Edition.v16
    | "17" => pure Edition.v17
    | _ => throwError "unknown Unicode edition"
  let body ← IO.FS.readFile filename.getString
  let some s := EmojiSets.propose body | throwError "unsupported property-of-strings script"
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
    let value := toExpr segment
    let size ← prove (mkApp2 (mkConst ``List.length [.zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) rows) count
    let valid ← prove (mkApp3 (mkConst ``EmojiSets.positives) ev kind rows) (toExpr true)
    let spelled ← prove (mkApp4 (mkConst ``JsProof.RegExp.Property.Spelling.part [.zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (mkConst ``EmojiSets.literal) first rows) value
    level := level.push (mkAppN (mkConst ``EmojiSets.leaf)
      #[ev,kind,first,rows,count,value,size,valid,spelled])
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
