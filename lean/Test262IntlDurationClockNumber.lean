import Test262IntlDurationClockLex
import Test262IntlDurationPatternInput
import Test262RoundMV

/-!
Distinguish mathematical decimal source integers from the actual integral binary64 value. Decimal conversion must be stable for every rounding choice admitted by ECMA-262. No exactness of the original spelling is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationClock
open Values Objects


open Iteration.Proposal (integer integral)
open Intl.Duration (Axis)

def source : Operand → Option Number
  | .safe => some (.ofNat (2^53-1))
  | .decimal n => RoundMV.evaluate ⟨false,n,0⟩

def Numeric : Operand → Number → Prop
  | .safe,x => x = .ofNat (2^53-1)
  | .decimal n,x => RoundMV.Stable ⟨false,n,0⟩ x

theorem numeric_source {raw n} (h : source raw = some n) : Numeric raw n := by
  cases raw with
  | safe => cases h; rfl
  | decimal k => exact RoundMV.evaluate_iff.mp h

def decode (raw : Operand) : Option Int := do
  let n ← source raw
  let z ← integer (.number n)
  guard (Number.ofInt z = n)
  return z

theorem decoded {raw z} (h : decode raw = some z) :
    Numeric raw (.ofInt z) ∧ NumberOps.Exact (.number (.ofInt z)) z := by
  rw [decode] at h
  obtain ⟨n,read,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨a,val,h⟩ := Assign.bind_some_iff.mp h
  by_cases same : Number.ofInt a = n
  · rw [guard,ite_eq_left same] at h
    cases h
    rw [same]
    exact ⟨numeric_source read,integral.mp val⟩
  · rw [guard,ite_eq_right same] at h
    cases h

def record : Fields → Option IntlDurationPattern.Fields
  | [] => some []
  | (k,v)::fields => do return (k,← decode v)::(← record fields)

inductive Literal : Fields → IntlDurationPattern.Fields → Prop where
  | nil : Literal [] []
  | cons : Numeric raw (.ofInt z) → NumberOps.Exact (.number (.ofInt z)) z →
      Literal rest fields → Literal ((k,raw)::rest) ((k,z)::fields)

theorem recorded {fields xs} (ok : record fields = some xs) : Literal fields xs := by
  induction fields generalizing xs with
  | nil => cases ok;exact .nil
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    rw [record] at ok
    obtain ⟨z,lit,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ys,more,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .cons (decoded lit).1 (decoded lit).2 (ih more)

end JsProof.Test262.IntlDurationClock
