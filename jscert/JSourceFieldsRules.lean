import JSourceFields
import ObjectDefineOwn

/-! Existing-property guards and ECMAScript ValidateAndApplyPropertyDescriptor.
The theorem includes every ordinary descriptor and every combination
of present or omitted fields. Validity is checked before the old-property
branch. The getter and setter slots have already been converted to the
callable-or-undefined representation of Fields. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

theorem Field.covers_getD {α : Type} [BEq α] [LawfulBEq α] (x : α) (a : Option α) :
    Concrete.covers (some x) a = true ↔ x = a.getD x := by
  cases a <;> simp [Concrete.covers]

theorem Field.bool_getD (f : Option Bool) :
    (f == some true) = false ↔ f.getD false = false := by
  cases f with
  | none => decide
  | some b => cases b <;> decide

theorem Field.flags_ok (old : Descriptor) (d : Fields) :
    Field.reflags old d = false ↔ old.configurable = true ∨
    d.configurable.getD old.configurable = false ∧
      old.enumerable = d.enumerable.getD old.enumerable := by
  unfold Field.reflags
  cases old.configurable <;> simp only [Bool.not_false, Bool.not_true, Bool.false_and,
    Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Field.bool_getD,
    Field.covers_getD] <;> simp

theorem Field.writes_ok (x : Objects.Value) (w c : Bool) (d : Fields) :
    Field.writes x w c d = false ↔ c = true ∨ w = true ∨
      d.writable.getD w = false ∧ x = d.value.getD x := by
  cases c <;> cases w <;> simp only [Field.writes,
    Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.or_eq_false_iff, Bool.not_eq_false', Field.bool_getD, Field.covers_getD] <;> simp

theorem Field.rebinds_ok (g s : Option ObjectId) (c : Bool) (d : Fields) :
    Field.rebinds g s c d = false ↔ c = true ∨
      g = d.getter.getD g ∧ s = d.setter.getD s := by
  cases c <;> simp only [Field.rebinds, Bool.not_false, Bool.not_true, Bool.false_and,
    Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Field.covers_getD] <;> simp

def Field.Prohibited (old : Descriptor) (d : Fields) : Prop :=
  holds (F.attributes_change_enumerable_on_non_configurable_2 (Field.attr old) (Field.desc d)) ∨
  (Execution.Guard.changesKind (Field.attr old).val (Field.desc d).val = true ∧
    old.configurable = false) ∨
  match old with
  | .data x w e c =>
      holds (F.attributes_change_data_on_non_configurable_2 (Field.data x w e c) (Field.desc d))
  | .accessor g s e c =>
      holds (F.attributes_change_accessor_on_non_configurable_2 (Field.access g s e c) (Field.desc d))

theorem Field.permitted_iff (old : Descriptor) (d : Fields) (valid : d.valid = true) :
    ¬Field.Prohibited old d ↔ Permitted old (d.merge old) := by
  cases old with
  | data x w e c =>
    simp only [Field.Prohibited, holds, Field.flags_op, Field.writes_op, Field.changed_kind,
      yes, Bits.flag_eq,valid,Bool.true_and,not_or,Bool.not_eq_true,Field.flags_ok,
      Field.writes_ok,Descriptor.configurable,Descriptor.enumerable]
    cases c <;> cases changed : d.accessor <;>
      simp [changed, Fields.merge, Permitted, Descriptor.configurable, Descriptor.enumerable]
  | accessor g s e c =>
    simp only [Field.Prohibited, holds, Field.flags_op, Field.rebinds_op, Field.changed_kind,
      yes, Bits.flag_eq,valid,Bool.true_and,not_or,Bool.not_eq_true,Field.flags_ok,
      Field.rebinds_ok,Descriptor.configurable,Descriptor.enumerable]
    cases c <;> cases changed : d.data <;>
      simp [changed, Fields.merge, Permitted, Descriptor.configurable, Descriptor.enumerable]

theorem Field.validate_iff (ext : Bool) (old next : Descriptor) (d : Fields) :
    validate ext (some old) d = some next ↔ d.valid = true ∧
      ¬Field.Prohibited old d ∧ next = d.merge old := by
  cases valid : d.valid
  · simp [validate, valid]
  · rw [Field.permitted_iff _ _ valid, ← compatible_iff]
    simp only [validate, valid, ite_true, true_and]
    split
    · rename_i good
      exact ⟨fun eq => ⟨good,(Option.some.inj eq).symm⟩,
        fun pair => congrArg some pair.2.symm⟩
    · rename_i bad
      exact ⟨fun eq => (nomatch eq),fun pair => False.elim (bad pair.1)⟩

theorem Field.define_iff (o : Object) (k : Key) (old : Descriptor) (d : Fields)
    (present : o.own k = some old) (after : Object) :
    define o k d = some after ↔ d.valid = true ∧ ¬Field.Prohibited old d ∧
      install o k (d.merge old) = after := by
  unfold define
  rw [present, Option.map_eq_some_iff]
  constructor
  · rintro ⟨next,step,done⟩
    obtain ⟨ok,guard,eq⟩ := (Field.validate_iff _ _ _ _).mp step
    exact ⟨ok,guard,eq ▸ done⟩
  · rintro ⟨ok,guard,done⟩
    exact ⟨_,(Field.validate_iff _ _ _ _).mpr ⟨ok,guard,rfl⟩,done⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.covers_getD
#print axioms JsProof.JSCert.Source.Field.bool_getD
#print axioms JsProof.JSCert.Source.Field.flags_ok
#print axioms JsProof.JSCert.Source.Field.writes_ok
#print axioms JsProof.JSCert.Source.Field.rebinds_ok
#print axioms JsProof.JSCert.Source.Field.permitted_iff
#print axioms JsProof.JSCert.Source.Field.validate_iff
#print axioms JsProof.JSCert.Source.Field.define_iff
