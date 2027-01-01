import JSourceBitsNormalize

/-! The same two quiet NaNs as JSourceBits.v, with independent checks
of their fields, the three source results, and the actual operators. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed

def Bits.q0 : Binary64 := 0x7ff8000000000000
def Bits.q1 : Binary64 := 0x7ff8000000000001

theorem Bits.payloads : Bits.q0.toNat = 9221120237041090560 ∧
    Bits.q1.toNat = 9221120237041090561 ∧ Bits.q0 ≠ Bits.q1 ∧
    Bits.isNaN Bits.q0 ∧ Bits.isNaN Bits.q1 := by
  unfold Bits.isNaN
  decide +kernel

/-- The source self-comparison succeeds for at least one of these words,
without assuming *which* NaN was distinguished by the source. -/
theorem Bits.some_strict_self (e : External Binary64) :
    strict_equality_test e (Bits.val Bits.q0) (Bits.val Bits.q0) = true ∨
    strict_equality_test e (Bits.val Bits.q1) (Bits.val Bits.q1) = true := by
  have ne := Bits.payloads.2.2.1
  rw [Bits.strict_word, Bits.strict_word]
  grind

theorem Bits.different_payloads (e : External Binary64) (nz : e.zero ≠ e.neg_zero) :
    ¬same_value e (Bits.val Bits.q0) (Bits.val Bits.q1) := by
  rw [Bits.same_word nz]
  exact Bits.payloads.2.2.1

theorem Bits.no_total (e : External Binary64) (h : Bits.Assumptions e) :
    ¬ (∀ x y, Bits.Strict e x y) ∧ ¬(∀ x y, Bits.Same e x y) ∧
      ¬(∀ x, Bits.Truthful e x) := by
  obtain ⟨_,_,neq,n0,n1⟩ := Bits.payloads
  refine ⟨fun p => neq ?_, fun p => neq ?_, fun p => neq ?_⟩
  · exact ((Bits.strict_iff h _ _).mp (p _ _) rfl n0).trans
      ((Bits.strict_iff h _ _).mp (p _ _) rfl n1).symm
  · exact (Bits.same_iff h.distinct _ _).mp (p _ _) n0 n1
  · exact ((Bits.truthful_iff h _).mp (p _) n0).trans ((Bits.truthful_iff h _).mp (p _) n1).symm

/-- A witness uses one particular assignment to the Coq parameters.
Fields unrelated to these comparisons are never hypotheses of the results. -/
def Bits.instance64 : External Binary64 where
  absolute x := (external.absolute (Number.ofBits x)).bits
  floor x := (external.floor (Number.ofBits x)).bits
  sign x := (external.sign (Number.ofBits x)).bits
  mult x y := (external.mult (Number.ofBits x) (Number.ofBits y)).bits
  from_string s := (external.from_string s).bits
  to_string x := external.to_string (Number.ofBits x)
  lt_bool x y := external.lt_bool (Number.ofBits x) (Number.ofBits y)
  int_of_char := external.int_of_char
  nan := Bits.q0
  zero := Number.posZero.bits
  neg_zero := Number.negZero.bits
  one := (Number.ofNat 1).bits
  infinity := Number.posInfinity.bits
  neg_infinity := Number.negInfinity.bits

theorem Bits.word_constants : Bits.Assumptions Bits.instance64 :=
  ⟨(Bits.nan_iff _).mpr Bits.payloads.2.2.2.1,rfl,rfl⟩

theorem Bits.word_results :
    convert_number_to_bool Bits.instance64 Bits.q1 = true ∧
    strict_equality_test Bits.instance64 (Bits.val Bits.q1) (Bits.val Bits.q1) = true ∧
    ¬same_value Bits.instance64 (Bits.val Bits.q0) (Bits.val Bits.q1) := by
  rw [Bits.truth_word, Bits.strict_word, Bits.same_word Bits.word_constants.distinct]
  decide +kernel

theorem Bits.typed_results :
    (F.convert_value_to_boolean_1 (Bits.typed Bits.q1)).val = flag false ∧
    (F.strict_equality_test_2 (Bits.typed Bits.q1) (Bits.typed Bits.q1)).val = flag false ∧
    (Bits.raw Bits.q0 == Bits.raw Bits.q1) = true := by
  rw [Bits.truth_op, Bits.strict_op, Bits.same_op]
  have n0 := (Bits.nan_iff _).mpr Bits.payloads.2.2.2.1
  have n1 := (Bits.nan_iff _).mpr Bits.payloads.2.2.2.2
  rw [n0, n1]
  exact ⟨rfl, rfl, rfl⟩

theorem Bits.zero_control (e : External Binary64) (h : Bits.Assumptions e) :
    Bits.normalize e e.zero = e.zero ∧ Bits.normalize e e.neg_zero = e.neg_zero ∧
    (F.strict_equality_test_2 (Bits.typed e.zero) (Bits.typed e.neg_zero)).val = flag true ∧
    (Bits.raw e.zero == Bits.raw e.neg_zero) = false := by
  have p := (Bits.pos_iff h e.zero).mpr rfl
  have n := (Bits.neg_iff h e.neg_zero).mpr rfl
  rw [Bits.strict_op, ← Bool.not_eq_true, Bits.same_op, Bits.normalize, Bits.normalize, p, n]
  exact ⟨rfl,rfl,rfl,by decide⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Bits.payloads
#print axioms JsProof.JSCert.Source.Bits.some_strict_self
#print axioms JsProof.JSCert.Source.Bits.different_payloads
#print axioms JsProof.JSCert.Source.Bits.no_total
#print axioms JsProof.JSCert.Source.Bits.word_constants
#print axioms JsProof.JSCert.Source.Bits.word_results
#print axioms JsProof.JSCert.Source.Bits.typed_results
#print axioms JsProof.JSCert.Source.Bits.zero_control
