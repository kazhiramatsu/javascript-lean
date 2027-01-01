import JSourceLiterals

/-! Relate the source predicates to the existing JavaScript truth tests.
No assumptions about the source string-number parser or decimal printer
are needed here. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed
variable {N : Type} {ext : External N} {rep : Encoding N}

theorem number_eq (rep : Encoding N) {x y : N} :
    rep.number x = rep.number y ↔ x = y := ⟨rep.injective,congrArg rep.number⟩

theorem Constants.pos (e : Constants ext rep) {n : N} :
    rep.number n = Number.posZero ↔ n = ext.zero := by
  rw [← e.zero,number_eq]

theorem Constants.neg (e : Constants ext rep) {n : N} :
    rep.number n = Number.negZero ↔ n = ext.neg_zero := by
  rw [← e.neg_zero,number_eq]

theorem Constants.notNumber (e : Constants ext rep) {n : N} :
    rep.number n = Number.nan ↔ n = ext.nan := by
  rw [← e.nan,number_eq]

theorem Constants.different (e : Constants ext rep) : ext.zero ≠ ext.neg_zero := by
  intro eq
  have same := congrArg rep.number eq
  rw [e.zero,e.neg_zero] at same
  contradiction

theorem truthBytes (s : Bytes) : Text.truth (widen s) = convert_string_to_bool s := by
  cases s <;> simp [widen,Text.truth,convert_string_to_bool]

variable [DecidableEq N]

theorem truthNumber (e : Constants ext rep) (n : N) :
    (rep.number n).truth = convert_number_to_bool ext n := by
  apply Bool.eq_iff_iff.mpr
  rw [Number.truth_iff]
  simp only [ne_eq,e.notNumber,e.pos,e.neg,convert_number_to_bool]
  split
  · next h =>
      simp only [Bool.false_eq_true,iff_false]
      intro ⟨a,b,c⟩
      exact h.elim b (Or.elim · c a)
  · next h =>
      exact ⟨fun _ => rfl, fun _ => ⟨fun a => h (.inr (.inr a)),fun b => h (.inl b),fun c => h (.inr (.inl c))⟩⟩

theorem truthPrim (e : Constants ext rep) (x : Prim N) :
    (datum rep x).truth = convert_prim_to_boolean ext x := by
  cases x with
  | prim_number => exact truthNumber e _
  | prim_string => exact truthBytes _
  | _ => rfl

theorem truthValue (e : Constants ext rep) (x : Val N) :
    (F.convert_value_to_boolean_1 (asVal rep x)).val =
      flag (convert_value_to_boolean ext x) := by
  change op {} "convert_value_to_boolean" [rawVal rep x] = _
  simp only [op,rawClean,List.all_cons,List.all_nil]
  cases x with
  | value_object => rfl
  | value_prim p =>
    rw [convert_value_to_boolean,← truthPrim e]
    rfl

theorem truthHolds (e : Constants ext rep) (x : Val N) :
    holds (F.convert_value_to_boolean_1 (asVal rep x)) ↔
      convert_value_to_boolean ext x = true := by
  unfold holds
  rw [truthValue e]
  simp [yes,flag]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.number_eq
#print axioms JsProof.JSCert.Source.Constants.pos
#print axioms JsProof.JSCert.Source.Constants.neg
#print axioms JsProof.JSCert.Source.Constants.notNumber
#print axioms JsProof.JSCert.Source.Constants.different
#print axioms JsProof.JSCert.Source.truthBytes
#print axioms JsProof.JSCert.Source.truthNumber
#print axioms JsProof.JSCert.Source.truthPrim
#print axioms JsProof.JSCert.Source.truthValue
#print axioms JsProof.JSCert.Source.truthHolds
