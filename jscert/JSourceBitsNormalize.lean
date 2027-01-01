import JSourceBitsRules

/-! A boundary adapter for the three checked operations. Normalizing a
payload is an explicit interpretation choice. It changes the source
word when necessary and is not a claim about the original extracted code. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed

def Bits.normalize (e : External Binary64) (x : Binary64) :=
  if (Number.ofBits x).isNaN then e.nan else x

variable {e : External Binary64}

theorem Bits.normalize_eq (e : External Binary64) (x : Binary64) (n : Bits.isNaN x) :
    Bits.normalize e x = e.nan := by
  exact ite_eq_left ((Number.isNaN_iff _).mpr ((Bits.nan_iff x).mpr n))

theorem Bits.normalize_iff (e : External Binary64) (x : Binary64) :
    Bits.normalize e x = x ↔ (Bits.isNaN x → x = e.nan) := by
  unfold Bits.normalize
  split <;> rename_i h <;> simp only [Number.isNaN_iff, Bits.nan_iff] at h <;> grind

theorem Bits.normal (e : External Binary64) (x : Binary64) :
    Bits.isNaN (Bits.normalize e x) → Bits.normalize e x = e.nan := by
  unfold Bits.normalize
  split <;> rename_i h <;> simp only [Number.isNaN_iff, Bits.nan_iff] at h <;> grind

theorem Bits.idempotent (e : External Binary64) (x : Binary64) :
    Bits.normalize e (Bits.normalize e x) = Bits.normalize e x :=
  (Bits.normalize_iff _ _).mpr (Bits.normal e x)

theorem Bits.preserved (h : Bits.Assumptions e) (x : Binary64) :
    Number.ofBits (Bits.normalize e x) = Number.ofBits x := by
  unfold Bits.normalize
  split
  · rename_i n
    exact h.nan.trans ((Number.isNaN_iff _).mp n).symm
  · rfl

/-- A word-valued interpretation preserving the Number and agreeing
on just ToBoolean has no freedom to change this adapter. -/
theorem Bits.unique (h : Bits.Assumptions e) (x y : Binary64) :
    Number.ofBits y = Number.ofBits x ∧ Bits.Truthful e y ↔ y = Bits.normalize e x := by
  rw [Bits.truthful_iff h y]
  refine ⟨fun a => ?_, ?_⟩
  · rcases (Bits.decoded y x).mp a.1 with eq | ⟨ny,nx⟩
    · subst y
      exact ((Bits.normalize_iff e x).mpr a.2).symm
    · exact (a.2 ny).trans (Bits.normalize_eq e x nx).symm
  · rintro rfl
    exact ⟨Bits.preserved h x, Bits.normal e x⟩

theorem Bits.typed_preserved (h : Bits.Assumptions e) (x : Binary64) :
    Bits.typed (Bits.normalize e x) = Bits.typed x := by
  rw [Bits.typed, Bits.typed, Bits.preserved h x]

/-- Both typed operations consume the original decoded values; the two
word arguments on the source side are interpreted by normalize. -/
theorem Bits.normalized_agreement (h : Bits.Assumptions e) (x y : Binary64) :
    let a := Bits.normalize e x
    let b := Bits.normalize e y
    (F.convert_value_to_boolean_1 (Bits.typed x)).val = flag (convert_number_to_bool e a) ∧
    (F.strict_equality_test_2 (Bits.typed x) (Bits.typed y)).val =
      flag (strict_equality_test e (Bits.val a) (Bits.val b)) ∧
    ((Bits.raw x == Bits.raw y) = true ↔ same_value e (Bits.val a) (Bits.val b)) := by
  have accepted : Bits.Domain e (fun z => Bits.normalize e z = z) :=
    fun z eq => (Bits.normalize_iff e z).mp eq
  have proof := (Bits.domain_iff h _).mpr accepted _ _
    (Bits.idempotent e x) (Bits.idempotent e y)
  simp only [Bits.Truthful, Bits.Strict, Bits.Same, Bits.typed_preserved h,
    Bits.same_op, Bits.preserved h] at proof
  simpa only [Bits.same_op] using proof

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Bits.normalize_eq
#print axioms JsProof.JSCert.Source.Bits.normalize_iff
#print axioms JsProof.JSCert.Source.Bits.normal
#print axioms JsProof.JSCert.Source.Bits.idempotent
#print axioms JsProof.JSCert.Source.Bits.preserved
#print axioms JsProof.JSCert.Source.Bits.unique
#print axioms JsProof.JSCert.Source.Bits.typed_preserved
#print axioms JsProof.JSCert.Source.Bits.normalized_agreement
