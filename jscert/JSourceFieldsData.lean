import JSourceFields

/-! Numeric-value patches. A non-writable, non-configurable descriptor
distinguishes the two zero signs, and treats all NaN payloads as equal.
The old and proposed values are unbounded choices of binary64 words. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Values

def Field.numeric (x : Binary64) : Objects.Value := .primitive (.number (Number.ofBits x))
def Field.patch (y : Binary64) : Fields := { value := some (Field.numeric y) }

theorem Field.numeric_eq (x y : Binary64) :
    Field.numeric x = Field.numeric y ↔ x = y ∨ Bits.isNaN x ∧ Bits.isNaN y := by
  simp only [Field.numeric, Objects.Value.primitive.injEq, Datum.number.injEq, Bits.decoded]

theorem Field.patch_data (y : Binary64) : holds (F.descriptor_is_data_1 (Field.desc (Field.patch y))) := by
  change op {} "descriptor_is_data" [.fields (Field.patch y)] = yes
  rw [routedCompute {} [.fields (Field.patch y)] Total.r164 (by simp [T.ok])]
  rfl

theorem Field.contains_iff (x y : Binary64) (w e c : Bool) :
    holds (F.descriptor_contains_2 (Field.attr (.data (Field.numeric x) w e c))
        (Field.desc (Field.patch y))) ↔
      x = y ∨ Bits.isNaN x ∧ Bits.isNaN y := by
  rw [Field.includes_iff, ← Field.numeric_eq]
  simp [Fields.full,Field.patch,Field.contains,Concrete.covers]

theorem Field.flags (old : Descriptor) (y : Binary64) :
    ¬holds (F.attributes_change_enumerable_on_non_configurable_2
      (Field.attr old) (Field.desc (Field.patch y))) := by
  rw [holds,Field.flags_op,yes,Bits.flag_eq]
  simp [Field.reflags,Field.patch,Concrete.covers]

theorem Field.changed_iff (x y : Binary64) (w e c : Bool) :
    holds (F.attributes_change_data_on_non_configurable_2
      (Field.data (Field.numeric x) w e c) (Field.desc (Field.patch y))) ↔
      c = false ∧ w = false ∧ ¬(x = y ∨ Bits.isNaN x ∧ Bits.isNaN y) := by
  rw [holds,Field.writes_op,yes,Bits.flag_eq, ← Field.numeric_eq]
  simp [Field.writes,Field.patch,Concrete.covers, and_assoc]

theorem Field.validate_numeric (x y : Binary64) (w e c ext : Bool) :
    validate ext (some (.data (Field.numeric x) w e c)) (Field.patch y) =
      if (c || w || decide (Number.ofBits x = Number.ofBits y)) then
        some (.data (Field.numeric y) w e c) else none := by
  have next : (Field.patch y).merge (.data (Field.numeric x) w e c) =
    .data (Field.numeric y) w e c := rfl
  simp only [validate,next,show (Field.patch y).valid = true from rfl, ite_true]
  cases c <;> cases w <;> simp [compatible,Descriptor.configurable,
    Descriptor.enumerable,Field.numeric]

/-- Source side with uncollapsed word equality. The field carrying a
replacement value is compared to the old value, in that order. -/
def Field.sourceContains (e : External Binary64) (x y : Binary64) :=
  same_value e (Bits.val y) (Bits.val x)

def Field.sourceChanged (e : External Binary64) (x y : Binary64) (w c : Bool) :=
  c = false ∧ w = false ∧ ¬Field.sourceContains e x y

theorem Field.source_contains_iff {a : External Binary64} (nz : a.zero ≠ a.neg_zero)
    (x y : Binary64) : Field.sourceContains a x y ↔ Bits.word y = Bits.word x := by
  rw [Field.sourceContains, Bits.same_word nz, Bits.word_eq]

theorem Field.source_changed_iff {a : External Binary64} (nz : a.zero ≠ a.neg_zero)
    (x y : Binary64) (w c : Bool) : Field.sourceChanged a x y w c ↔
      c = false ∧ w = false ∧ ¬(Bits.word y = Bits.word x) := by
  rw [Field.sourceChanged,Field.source_contains_iff nz]

theorem Field.change_diff {a : External Binary64} (nz : a.zero ≠ a.neg_zero)
    (x y : Binary64) (w e c : Bool) :
    (¬(holds (F.attributes_change_data_on_non_configurable_2
      (Field.data (Field.numeric x) w e c) (Field.desc (Field.patch y))) ↔
      Field.sourceChanged a x y w c)) ↔
      c = false ∧ w = false ∧ x ≠ y ∧ Bits.isNaN x ∧ Bits.isNaN y := by
  rw [Field.changed_iff,Field.source_changed_iff nz,Bits.word_eq]
  grind

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.numeric_eq
#print axioms JsProof.JSCert.Source.Field.patch_data
#print axioms JsProof.JSCert.Source.Field.contains_iff
#print axioms JsProof.JSCert.Source.Field.flags
#print axioms JsProof.JSCert.Source.Field.changed_iff
#print axioms JsProof.JSCert.Source.Field.validate_numeric
#print axioms JsProof.JSCert.Source.Field.source_contains_iff
#print axioms JsProof.JSCert.Source.Field.source_changed_iff
#print axioms JsProof.JSCert.Source.Field.change_diff
