import JSourceBits

/-! Consequences for the actual typed operators. Unlike the abstract
`Encoding` bridge, this comparison starts with arbitrary 64-bit words. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed

def Bits.raw (x : Binary64) := rawVal canonical (Bits.val (Number.ofBits x))
def Bits.typed (x : Binary64) := asVal canonical (Bits.val (Number.ofBits x))

variable {e : External Binary64}

theorem Bits.truth_op (x : Binary64) :
    (F.convert_value_to_boolean_1 (Bits.typed x)).val = flag (Number.ofBits x).truth := by
  rw [Bits.typed, truthValue witnessed.toConstants]
  exact congrArg flag (truthNumber witnessed.toConstants (Number.ofBits x)).symm

theorem Bits.strict_op (x y : Binary64) :
    (F.strict_equality_test_2 (Bits.typed x) (Bits.typed y)).val =
      flag ((Number.ofBits x).strictEqual (Number.ofBits y)) := by
  rw [Bits.typed, Bits.typed, strictValue witnessed.toConstants]
  exact congrArg flag (strictNumber witnessed.toConstants (Number.ofBits x) (Number.ofBits y)).symm

theorem Bits.same_op (x y : Binary64) :
    (Bits.raw x == Bits.raw y) = true ↔
      (Number.ofBits x).sameValue (Number.ofBits y) = true := by
  simp only [Bits.raw,rawSame,Bits.val,Val.value_prim.injEq,Prim.prim_number.injEq,
    Number.sameValue_iff]

def Bits.Truthful (e : External Binary64) (x : Binary64) : Prop :=
  (F.convert_value_to_boolean_1 (Bits.typed x)).val = flag (convert_number_to_bool e x)

def Bits.Strict (e : External Binary64) (x y : Binary64) : Prop :=
  (F.strict_equality_test_2 (Bits.typed x) (Bits.typed y)).val =
    flag (strict_equality_test e (Bits.val x) (Bits.val y))

def Bits.Same (e : External Binary64) (x y : Binary64) : Prop :=
  ((Bits.raw x == Bits.raw y) = true ↔ same_value e (Bits.val x) (Bits.val y))

theorem Bits.flag_eq (a b : Bool) : flag a = flag b ↔ a = b := by simp [flag]

theorem Bits.truthful_iff (h : Bits.Assumptions e) (x : Binary64) :
    Bits.Truthful e x ↔ (Bits.isNaN x → x = e.nan) := by
  rw [Bits.Truthful, Bits.truth_op, Bits.flag_eq]
  have d := Bits.truth_diff h x
  unfold Bits.other at d
  grind

theorem Bits.strict_iff (h : Bits.Assumptions e) (x y : Binary64) :
    Bits.Strict e x y ↔ (x = y → Bits.isNaN x → x = e.nan) := by
  rw [Bits.Strict, Bits.strict_op, Bits.flag_eq]
  have d := Bits.strict_diff h x y
  unfold Bits.other at d
  grind

theorem Bits.same_iff (nz : e.zero ≠ e.neg_zero) (x y : Binary64) :
    Bits.Same e x y ↔ (Bits.isNaN x → Bits.isNaN y → x = y) := by
  rw [Bits.Same, Bits.same_op]
  have d := Bits.same_diff nz x y
  grind

/-- Equality of JS numbers is faithful on exactly the domains with
at most one NaN. The distinguished constant need not belong to S. -/
theorem Bits.same_domain (nz : e.zero ≠ e.neg_zero) (S : Binary64 → Prop) :
    (∀ x y, S x → S y → Bits.Same e x y) ↔
    (∀ x y, S x → S y → Number.ofBits x = Number.ofBits y → x = y) := by
  simp only [Bits.same_iff nz, Bits.decoded]
  exact ⟨fun h x y sx sy d => Or.elim d id (fun q => h x y sx sy q.1 q.2),
    fun h x y sx sy nx ny => h x y sx sy (.inr ⟨nx, ny⟩)⟩

def Bits.Domain (e : External Binary64) (S : Binary64 → Prop) : Prop :=
  ∀ x, S x → Bits.isNaN x → x = e.nan

theorem Bits.strict_domain (h : Bits.Assumptions e) (S : Binary64 → Prop) :
    (∀ x y, S x → S y → Bits.Strict e x y) ↔ Bits.Domain e S := by
  simp only [Bits.strict_iff h]
  exact ⟨fun p x sx => p x x sx sx rfl, fun p x _ sx _ _ => p x sx⟩

theorem Bits.truth_domain (h : Bits.Assumptions e) (S : Binary64 → Prop) :
    (∀ x, S x → Bits.Truthful e x) ↔ Bits.Domain e S := by
  simp only [Bits.truthful_iff h, Bits.Domain]

/-- Simultaneous agreement on all pairs, including diagonal pairs.
No finiteness or closure under arithmetic is assumed for S. -/
theorem Bits.domain_iff (h : Bits.Assumptions e) (S : Binary64 → Prop) :
    (∀ x y, S x → S y → Bits.Truthful e x ∧ Bits.Strict e x y ∧ Bits.Same e x y)
    ↔ Bits.Domain e S := by
  refine ⟨fun m x sx => (Bits.truthful_iff h x).mp (m x x sx sx).1, ?_⟩
  intro p x y sx sy
  refine ⟨(Bits.truthful_iff h x).mpr (p x sx), (Bits.strict_iff h x y).mpr (fun _ => p x sx),
    (Bits.same_iff h.distinct x y).mpr ?_⟩
  intro nx ny
  exact (p x sx nx).trans (p y sy ny).symm

def Bits.encoding {S : Binary64 → Prop} (p : Bits.Domain e S) : Encoding (Subtype S) :=
  ⟨fun x => Number.ofBits x.val, fun {x y} eq => Subtype.ext <|
    ((Bits.decoded x.val y.val).mp eq).elim id
      (fun h => (p x.val x.property h.1).trans (p y.val y.property h.2).symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Bits.truth_op
#print axioms JsProof.JSCert.Source.Bits.strict_op
#print axioms JsProof.JSCert.Source.Bits.same_op
#print axioms JsProof.JSCert.Source.Bits.flag_eq
#print axioms JsProof.JSCert.Source.Bits.truthful_iff
#print axioms JsProof.JSCert.Source.Bits.strict_iff
#print axioms JsProof.JSCert.Source.Bits.same_iff
#print axioms JsProof.JSCert.Source.Bits.same_domain
#print axioms JsProof.JSCert.Source.Bits.strict_domain
#print axioms JsProof.JSCert.Source.Bits.truth_domain
#print axioms JsProof.JSCert.Source.Bits.domain_iff
