import Test262IntlRoundInputNumber
import Test262IntlPlainNumberLex


/-!
ECMA-402 §16.5.16. Distinguish a number literal from an unrounded
string argument. Shortest decimal spelling is checked before dispatch
for numbers. Negative zero takes its own branch before ToString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainNumber
open Values Objects


open Intl

set_option exponentiation.threshold 4096

def Literal.signed (l : Literal) (n : Number) := if l.minus then n.negate else n

def suggest (negative : Bool) (s : Text) : Text :=
  match Round.parse s with
  | none => []
  | some x =>
    if x.coefficient = 0 then [48] else
      let (c,e) := NumberText.Witness.trim x.coefficient (-(x.places : Int)) (x.places+1)
      NumberText.signed negative (NumberText.layout ⟨c,(e+1074).toNat⟩)

def numeric (n : Number) (hint : Text) : Option Round.Decimal :=
  if n = .negZero then some ⟨true,0,0⟩ else
    if NumberText.Witness.accepts n hint then Round.parse hint else none

def literal (l : Literal) : Option Round.Decimal := do
  let n ← NumericText.toNumber l.raw
  numeric (l.signed n) (suggest l.minus l.raw)

inductive Mathematical : Number → Round.Decimal → Prop where
  | minusZero : Mathematical .negZero ⟨true,0,0⟩
  | rendered {n x} : n ≠ .negZero → NumberText.render n = some (NumberText.spelling n) →
      Round.Exact (NumberText.spelling n) x → Mathematical n x

def FromLiteral (l : Literal) (x : Round.Decimal) :=
  ∃ n, NumericText.toNumber l.raw = some n ∧ Mathematical (l.signed n) x

theorem original {n hint x} (ok : numeric n hint = some x) : Mathematical n x := by
  unfold numeric at ok
  split at ok
  next eq => cases eq;cases ok;exact .minusZero
  next ne =>
    split at ok
    next yes =>
      have checked := NumberText.Witness.rendered yes
      have same := (NumberText.render_iff.mp checked).1
      exact .rendered ne (by rw [same];exact checked) (by rw [same];exact Round.parsed ok)
    next => cases ok

theorem converted {l x} (ok : literal l = some x) : FromLiteral l x := by
  obtain ⟨n,h,k⟩ := Assign.bind_some_iff.mp ok
  exact ⟨n,h,original k⟩

end JsProof.Test262.IntlPlainNumber
