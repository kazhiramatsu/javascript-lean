import Test262ForInAccumulateFactory

/-!
Predicates after the loop. A negative search rejects any matching
substring. Positive conjunctions require every match and the complete
order of observed arguments. The assertion form compares two alternative
whole strings by strict equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)
open ForInEval (found Join series)
open Objects.Strings

inductive Guard where
  | contains (mode : Join) (needles : List Text) (excluded : Option Text)
  | either (a b : Text)
  deriving Lean.ToExpr

def absent (s : Text) : Option Text → Bool
  | none => true
  | some q => !(found s q)

def Missing (s : Text) : Option Text → Prop
  | none => True
  | some q => ∀ i, ¬Occurrence.At s q i

theorem absent_iff {s q} : absent s q = true ↔ Missing s q := by
  cases q with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some q =>
    constructor
    · intro h i atI
      have hit := ForInEval.found_iff.mpr (show ∃ n, Occurrence.At s q n from ⟨i,atI⟩)
      rw [absent,hit] at h
      cases h
    · intro miss
      rw [absent]
      cases hit : found s q with
      | false => rfl
      | true =>
        obtain ⟨i,matchAt⟩ := ForInEval.found_iff.mp hit
        exact False.elim (miss i matchAt)

def Guard.check (s : Text) : Guard → Bool
  | .contains mode qs unwanted => (series mode s qs).1 && absent s unwanted
  | .either x y => decide (s = x) || decide (s = y)

def Guard.Holds (s : Text) : Guard → Prop
  | .contains mode qs unwanted =>
    (∀ q ∈ qs, ∃ i, Occurrence.At s q i) ∧ (series mode s qs).2 = qs ∧ Missing s unwanted
  | .either x y => s = x ∨ s = y

theorem guard_iff {s q} : Guard.check s q = true ↔ Guard.Holds s q := by
  cases q with
  | contains =>
    rw [Guard.check,Guard.Holds,Bool.and_eq_true,absent_iff]
    exact ⟨fun h => ⟨ForInEval.success.mp h.1,ForInEval.all_calls h.1,h.2⟩,
      fun h => ⟨ForInEval.success.mpr h.1,h.2.2⟩⟩
  | either =>
    rw [Guard.check,Guard.Holds,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]

end JsProof.Test262.ForInAccumulate
