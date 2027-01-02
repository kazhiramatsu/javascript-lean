import ReplayBasis
import Test262RegExpUnicodeRows
import FlowClassRegExpUnicodeRowsFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 4096
open JsProof.Test262

open Lean Meta in
elab "unicodeRowsSnapshot%" id:str : term => do
  let file := id.getString
  let body ← IO.FS.readFile (file ++ ".body")
  let header ← IO.FS.readFile (file ++ ".header")
  let raw ← IO.FS.readFile (file ++ ".raw")
  unless raw == header ++ body do throwError "incorrect Unicode script split"
  let mut parts : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 290 && (pending.endsWith ";" || pending.endsWith ";\r") then
      parts := parts.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  parts := parts.push pending
  unless RegExpModifierParts.join parts.toList == body do throwError "incorrect Unicode cuts"
  let certify := fun (lhs rhs : Expr) => do
    let t ← mkEq lhs rhs
    let proof ← mkAuxLemma [] t (← mkEqRefl rhs)
    pure (mkConst proof)
  let mut offset := 0
  let mut pieces : Array RegExpModifierParts.Slice := #[]
  let mut blocks : Array Expr := #[]
  for fragment in parts do
    let width := fragment.utf8ByteSize
    let some ts := RegExpModifierParts.scanAt offset width fragment |
      throwError "unsupported Unicode token"
    let n := toExpr offset
    let size := toExpr width
    let s := toExpr fragment
    let tokens := Lean.ShareCommon.shareCommon (toExpr ts)
    let measured ← certify (mkApp (mkConst ``String.utf8ByteSize) s) size
    let scanned ← certify (mkApp3 (mkConst ``RegExpModifierParts.scanAt) n size s)
      (Lean.ShareCommon.shareCommon (toExpr (some ts)))
    let ended ← certify (mkApp (mkConst ``RegExpModifierParts.terminal) tokens) (toExpr true)
    blocks := blocks.push (mkAppN (mkConst ``RegExpUnicodeRows.Batch.push)
       #[n,size,s,tokens,measured,scanned,ended])
    pieces := pieces.push ⟨fragment,offset,width,ts⟩
    offset := offset+width
  let mut source := mkApp (mkConst ``RegExpUnicodeRows.Batch.done) (toExpr offset)
  for block in blocks.reverse do source := mkApp block source
  let some groups := RegExpUnicodeRows.parse (RegExpModifierParts.tokens pieces.toList)
    | throwError "unsupported Unicode exec script"
  let mut receipt := mkConst ``RegExpUnicodeRows.Receipt.empty
  for g in groups.reverse do
    let entry := Lean.ShareCommon.shareCommon (toExpr g)
    let ok ← certify (mkApp (mkConst ``RegExpUnicodeRows.Group.check) entry) (toExpr true)
    receipt := mkApp3 (mkConst ``RegExpUnicodeRows.Receipt.push) entry ok receipt
  return mkApp2 (mkConst ``RegExpUnicodeRows.Snapshot.mk) source receipt
