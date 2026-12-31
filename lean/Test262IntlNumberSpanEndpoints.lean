import Test262IntlNumberSpanLex
import Test262IntlPlainNumberInput

/-!
ECMA-402 §16.5.16. A Number enters through its checked shortest
spelling. A positive decimal string enters through its exact mathematical
value. Require at most twenty digits, well within the finite magnitude
range and outside RoundMVResult's long-input latitude.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


set_option exponentiation.threshold 4096
open Intl.Round (Decimal Exact)
open IntlPlainNumber (literal FromLiteral converted)

def readText (s : Text) : Option Decimal := do
  guard (s.length ≤ 20)
  let x ← Intl.Round.parse s
  guard (x.negative = false ∧ x.places = 0 ∧ x.coefficient ≠ 0)
  return x

structure Preserved (s : Text) (x : Decimal) : Prop where
  width : s.length ≤ 20
  exact : Exact s x
  positive : x.negative = false ∧ x.places = 0 ∧ x.coefficient ≠ 0
  finite : x.denominator ≤ x.coefficient * 2^1022 ∧ x.coefficient ≤ x.denominator * 2^1023

theorem preserved {s x} (ok : readText s = some x) : Preserved s x := by
  obtain ⟨_,width,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨value,parse,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,positive,endAt⟩ := Assign.bind_some_iff.mp more
  cases endAt
  unfold guard at positive width
  split at width
  next size =>
    split at positive
    next gt =>
      have code := Intl.Round.parsed parse
      exact ⟨size,code,gt,code.normal gt.2.2⟩
    next => cases positive
  next => cases width

def convert : Pair → Option (Decimal × Decimal)
  | .numbers x y => do return (← literal x,← literal y)
  | .strings x y => do return (← readText x,← readText y)

inductive Converted : Pair → Decimal → Decimal → Prop where
  | numbers : FromLiteral x a → FromLiteral y b → Converted (.numbers x y) a b
  | strings : Preserved x a → Preserved y b → Converted (.strings x y) a b

theorem exactAmount {v a b} (ok : convert v = some (a,b)) : Converted v a b := by
  cases v <;>
    obtain ⟨x,left,more⟩ := Assign.bind_some_iff.mp ok <;>
    obtain ⟨y,right,endAt⟩ := Assign.bind_some_iff.mp more <;>
    cases endAt
  · exact .numbers (converted left) (converted right)
  · exact .strings (preserved left) (preserved right)

end JsProof.Test262.IntlNumberSpan
