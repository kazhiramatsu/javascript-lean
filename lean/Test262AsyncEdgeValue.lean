import Test262AsyncEdgeQueue
import NumberPrecision

set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncEdge

def value : Option Nat → Async.Value
  | none => Async.undef
  | some n => .scalar (.number (Values.Number.ofNat n))

def Safe : Option Nat → Prop
  | none => True
  | some n => n ≤ 2^53

instance (v : Option Nat) : Decidable (Safe v) := by
  cases v <;> unfold Safe <;> infer_instance

theorem same_iff {a b : Option Nat} (ha : Safe a) (hb : Safe b) :
    (value a).same (value b) = true ↔ a = b := by
  rw [Async.Value.same_iff]
  constructor
  · intro eq
    cases a <;> cases b
    · rfl
    · cases eq
    · cases eq
    · have numbers := Values.Datum.number.inj (Async.Value.scalar.inj eq)
      exact congrArg some (Values.Number.natural_injective ha hb numbers)
  · rintro rfl; rfl

end JsProof.Test262.AsyncEdge
