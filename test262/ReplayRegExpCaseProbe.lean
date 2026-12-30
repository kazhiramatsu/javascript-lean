import ReplayBasis
import Test262RegExpCaseProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 4096
open JsProof.Test262

open Lean Meta in
elab "caseProbeSnapshot%" id:str : term => do
  let file := id.getString
  let body ← IO.FS.readFile (file ++ ".body")
  let header ← IO.FS.readFile (file ++ ".header")
  let raw ← IO.FS.readFile (file ++ ".raw")
  unless raw == header ++ body do throwError "incorrect Unicode script split"
  let mut parts : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if !line.isEmpty && pending.utf8ByteSize >= 190 && (pending.endsWith ";" || pending.endsWith ";\r") then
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
    let positive ← certify (mkApp (mkConst ``RegExpCaseProbe.hasSize) size) (toExpr true)
    let ok ← certify (mkApp2 (mkConst ``RegExpCaseProbe.accepted) n tokens) (toExpr true)
    let slice := mkApp4 (mkConst ``RegExpModifierParts.Slice.mk) s n size tokens
    let valid ← mkAuxLemma [] (mkApp (mkConst ``RegExpCaseProbe.Block) slice)
      (mkAppN (mkConst ``RegExpCaseProbe.block)
        #[n,size,s,tokens,measured,positive,scanned,ended,ok])
    blocks := blocks.push (mkApp5 (mkConst ``RegExpCaseProbe.Batch.push)
      n size s tokens (mkConst valid))
    offset := offset + width
  let mut source := mkApp (mkConst ``RegExpCaseProbe.Batch.done) (toExpr offset)
  for block in blocks.reverse do source := mkApp block source
  return source
