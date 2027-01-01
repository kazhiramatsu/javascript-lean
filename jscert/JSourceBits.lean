import JSourceControls

/-! The source declarations specialized to word-preserving equality.
The Coq check in JSourceBits.v specializes Flocq's two round trips and
projects these three predicates to bounded words. This file works over
all UInt64 inputs, with no assumption that the decoder is injective. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed

/-- Only the words for these three Coq parameters matter. Any sign and
any nonzero NaN payload is admissible for the distinguished constant. -/
structure Bits.Assumptions (e : External Binary64) : Prop where
  nan : Number.ofBits e.nan = Number.nan
  pos : e.zero = Number.posZero.bits
  neg : e.neg_zero = Number.negZero.bits

def Bits.isNaN (x : Binary64) : Prop :=
  Binary64.exponent x = 2047 ∧ Binary64.fraction x ≠ 0

def Bits.other (e : External Binary64) (x : Binary64) : Prop :=
  Bits.isNaN x ∧ x ≠ e.nan

def Bits.val {N : Type} (x : N) : Val N := .value_prim (.prim_number x)

variable {e : External Binary64}

theorem Bits.truth_word (e : External Binary64) (x : Binary64) :
    convert_number_to_bool e x = true ↔ ¬(x = e.zero ∨ x = e.neg_zero ∨ x = e.nan) := by
  simp [convert_number_to_bool]

theorem Bits.strict_word (e : External Binary64) (x y : Binary64) :
    strict_equality_test e (Bits.val x) (Bits.val y) = true ↔
      x ≠ e.nan ∧ y ≠ e.nan ∧ (x = y ∨ x = e.zero ∧ y = e.neg_zero ∨
        x = e.neg_zero ∧ y = e.zero) := by
  simp only [strict_equality_test, Bits.val, type_of, type_of_prim, ite_true,
    equality_test_for_same_type]
  grind

theorem Bits.same_word (nz : e.zero ≠ e.neg_zero) (x y : Binary64) :
    same_value e (Bits.val x) (Bits.val y) ↔ x = y := by
  simp [same_value, Bits.val, type_of, type_of_prim]
  grind

theorem Bits.Assumptions.distinct (h : Bits.Assumptions e) : e.zero ≠ e.neg_zero := by
  rw [h.pos, h.neg]
  decide +kernel

theorem Bits.decoded (x y : Binary64) :
    Number.ofBits x = Number.ofBits y ↔ x = y ∨ Bits.isNaN x ∧ Bits.isNaN y := by
  rw [← Number.sameValue_iff]
  exact Number.same_encoding x y

theorem Bits.pos_iff (h : Bits.Assumptions e) (x : Binary64) :
    Number.ofBits x = Number.posZero ↔ x = e.zero := by
  rw [h.pos]
  have no : ¬Bits.isNaN Number.posZero.bits := by unfold Bits.isNaN; decide +kernel
  simpa only [Number.ofBits_bits, no, and_false, or_false] using
    (Bits.decoded x Number.posZero.bits)

theorem Bits.neg_iff (h : Bits.Assumptions e) (x : Binary64) :
    Number.ofBits x = Number.negZero ↔ x = e.neg_zero := by
  rw [h.neg]
  have no : ¬Bits.isNaN Number.negZero.bits := by unfold Bits.isNaN; decide +kernel
  simpa only [Number.ofBits_bits, no, and_false, or_false] using
    (Bits.decoded x Number.negZero.bits)

theorem Bits.nan_iff (x : Binary64) : Number.ofBits x = Number.nan ↔ Bits.isNaN x :=
  Number.nan_encoding x

theorem Bits.nan_excludes_zero (h : Bits.Assumptions e) (x : Binary64) (hx : Bits.isNaN x) :
    x ≠ e.zero ∧ x ≠ e.neg_zero := by
  have n := (Bits.nan_iff x).mpr hx
  rw [Ne, ← Bits.pos_iff h x, Ne, ← Bits.neg_iff h x, n]
  constructor <;> intro h <;> cases h

/-- Exactly the non-designated NaNs become truthy under the source rule. -/
theorem Bits.truth_diff (h : Bits.Assumptions e) (x : Binary64) :
    (Number.ofBits x).truth ≠ convert_number_to_bool e x ↔ Bits.other e x := by
  have base := (Bits.nan_iff _).mp h.nan
  have exclude := Bits.nan_excludes_zero h x
  rw [Ne, Bool.eq_iff_iff]
  simp only [ne_eq, Bits.truth_word, Number.truth_iff, Bits.nan_iff,
    Bits.pos_iff h, Bits.neg_iff h, Bits.other]
  grind

/-- Distinct payloads are never strictly equal on either side. The
difference is on the diagonal, when x is a non-designated NaN. -/
theorem Bits.strict_diff (h : Bits.Assumptions e) (x y : Binary64) :
    (Number.ofBits x).strictEqual (Number.ofBits y) ≠
      strict_equality_test e (Bits.val x) (Bits.val y) ↔ x = y ∧ Bits.other e x := by
  have base := (Bits.nan_iff _).mp h.nan
  have left := Bits.nan_excludes_zero h x
  have right := Bits.nan_excludes_zero h y
  rw [Ne, Bool.eq_iff_iff]
  simp only [ne_eq, Bits.strict_word, Number.strictEqual_iff, Bits.nan_iff,
    Bits.pos_iff h, Bits.neg_iff h, Bits.decoded, Bits.other]
  grind

/-- Unlike strict comparison, SameValue differs exactly off the diagonal
when both arguments are NaNs. No condition on the designated NaN is needed. -/
theorem Bits.same_diff (nz : e.zero ≠ e.neg_zero) (x y : Binary64) :
    (¬((Number.ofBits x).sameValue (Number.ofBits y) = true ↔
      same_value e (Bits.val x) (Bits.val y))) ↔ x ≠ y ∧ Bits.isNaN x ∧ Bits.isNaN y := by
  rw [Bits.same_word nz, Number.sameValue_iff, Bits.decoded]
  grind

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Bits.truth_word
#print axioms JsProof.JSCert.Source.Bits.strict_word
#print axioms JsProof.JSCert.Source.Bits.same_word
#print axioms JsProof.JSCert.Source.Bits.Assumptions.distinct
#print axioms JsProof.JSCert.Source.Bits.decoded
#print axioms JsProof.JSCert.Source.Bits.pos_iff
#print axioms JsProof.JSCert.Source.Bits.neg_iff
#print axioms JsProof.JSCert.Source.Bits.nan_iff
#print axioms JsProof.JSCert.Source.Bits.nan_excludes_zero
#print axioms JsProof.JSCert.Source.Bits.truth_diff
#print axioms JsProof.JSCert.Source.Bits.strict_diff
#print axioms JsProof.JSCert.Source.Bits.same_diff
