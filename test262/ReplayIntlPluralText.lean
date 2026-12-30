import ReplayBasis
import Test262IntlPluralText

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralTextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralText.lexAll body | throwError "unsupported intlPluralText token"
  let some p := IntlPluralText.parse ts | throwError "unsupported intlPluralText script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

namespace PluralTextReplay
open Lean Meta

def rows (f : Name) (ns : List Nat) : MetaM Expr := do
  let fn := mkConst f
  let mut evidence := mkApp (mkConst ``IntlPluralText.Split.nil) fn
  let mut tail : List Nat := []
  for n in ns.reverse do
    let equation ← mkEq (mkApp fn (toExpr n)) (toExpr true)
    let localProof := mkConst (← mkAuxLemma [] equation (← mkEqRefl (toExpr true)))
    let combined := mkApp5 (mkConst ``IntlPluralText.Split.cons)
      fn (toExpr n) (toExpr tail) localProof evidence
    tail := n::tail
    let ty := mkApp2 (mkConst ``IntlPluralText.Split.claims) fn (toExpr tail)
    evidence := mkConst (← mkAuxLemma [] ty combined)
  return evidence

def justify (p : IntlPluralText.Program) : MetaM Expr := do
  let argument := ShareCommon.shareCommon (toExpr p)
  let first ← rows ``IntlPluralExact.numeralOK p.samples.numbers
  let second ← rows ``IntlPluralText.row p.samples.numbers
  return mkApp4 (mkConst ``IntlPluralText.Split.finish) argument
    (← mkEqRefl (toExpr true)) first second
end PluralTextReplay

elab "intlPluralRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralText.lexAll body | throwError "unsupported plural numeral token"
  let some p := IntlPluralText.parse ts | throwError "unsupported plural numeral statement"
  PluralTextReplay.justify p
