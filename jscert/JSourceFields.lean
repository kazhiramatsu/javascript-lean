import JSourceBitsWords
import JGuardFacts

/-! The concrete fields passed to DefineOwnProperty. A missing field in
a patch differs from a present field carrying undefined. The equations
below compute the typed guard itself rather than trusting an independent
Boolean approximation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

def Field.desc (d : Fields) : E .t_descriptor := ⟨.fields d, .fields d⟩
def Field.data (x : Objects.Value) (w e c : Bool) : E .t_attributes_data :=
  ⟨.attr (.data x w e c), .data x w e c⟩
def Field.access (g s : Option ObjectId) (e c : Bool) : E .t_attributes_accessor :=
  ⟨.attr (.accessor g s e c), .accessor g s e c⟩

def Field.attr : Descriptor → E .t_attributes
  | .data x w e c => F.attributes_data_of_1 (Field.data x w e c)
  | .accessor g s e c => F.attributes_accessor_of_1 (Field.access g s e c)

def Field.contains (a b : Fields) : Bool :=
  covers a.value b.value && covers a.writable b.writable && covers a.getter b.getter &&
  covers a.setter b.setter && covers a.enumerable b.enumerable && covers a.configurable b.configurable

def Field.reflags (old : Descriptor) (d : Fields) : Bool :=
  !old.configurable && (d.configurable == some true || !covers (some old.enumerable) d.enumerable)

def Field.writes (x : Objects.Value) (w c : Bool) (d : Fields) : Bool :=
  !c && !w && (d.writable == some true || !covers (some x) d.value)

def Field.rebinds (g s : Option ObjectId) (c : Bool) (d : Fields) : Bool :=
  !c && (!covers (some g) d.getter || !covers (some s) d.setter)

theorem Field.attr_val (old : Descriptor) : (Field.attr old).val = T.attr old := by
  cases old with
  | data x w e c =>
    change op {} "attributes_data_of" [.attr (.data x w e c)] = _
    rw [routedCompute {} [.attr (.data x w e c)] Total.r100 (by simp [T.ok])]
    rfl
  | accessor g s e c =>
    change op {} "attributes_accessor_of" [.attr (.accessor g s e c)] = _
    rw [routedCompute {} [.attr (.accessor g s e c)] Total.r89 (by simp [T.ok])]
    rfl

theorem Field.as_full (old : Descriptor) :
    F.descriptor_of_attributes_1 (Field.attr old) = Field.desc (Fields.full old) := by
  apply Subtype.ext
  change op {} "descriptor_of_attributes" [(Field.attr old).val] = _
  rw [Field.attr_val, routedCompute {} [.attr old] Total.r166 (by simp [T.ok])]
  rfl

theorem Field.includes_op (a b : Fields) :
    (F.descriptor_contains_2 (Field.desc a) (Field.desc b)).val = flag (Field.contains a b) := by
  change op {} "descriptor_contains" [.fields a, .fields b] = _
  rw [routedCompute {} [.fields a, .fields b] Total.r158 (by simp [T.ok])]
  rfl

theorem Field.includes_iff (old : Descriptor) (d : Fields) :
    holds (F.descriptor_contains_2 (Field.attr old) (Field.desc d)) ↔
    Field.contains (Fields.full old) d = true := by
  change holds (F.descriptor_contains_2 (F.descriptor_of_attributes_1 (Field.attr old)) _) ↔ _
  rw [Field.as_full, holds, Field.includes_op, yes, Bits.flag_eq]

theorem Field.flags_op (old : Descriptor) (d : Fields) :
    (F.attributes_change_enumerable_on_non_configurable_2 (Field.attr old) (Field.desc d)).val =
      flag (Field.reflags old d) := by
  change op {} "attributes_change_enumerable_on_non_configurable"
    [(Field.attr old).val, .fields d] = _
  rw [Field.attr_val, routedCompute {} [.attr old, .fields d] Total.r95 (by simp [T.ok])]
  rfl

theorem Field.writes_op (x : Objects.Value) (w e c : Bool) (d : Fields) :
    (F.attributes_change_data_on_non_configurable_2 (Field.data x w e c) (Field.desc d)).val =
      flag (Field.writes x w c d) := by
  change op {} "attributes_change_data_on_non_configurable" [.attr (.data x w e c), .fields d] = _
  rw [routedCompute {} [.attr (.data x w e c), .fields d] Total.r94 (by simp [T.ok])]
  rfl

theorem Field.rebinds_op (g s : Option ObjectId) (e c : Bool) (d : Fields) :
    (F.attributes_change_accessor_on_non_configurable_2
      (Field.access g s e c) (Field.desc d)).val =
      flag (Field.rebinds g s c d) := by
  change op {} "attributes_change_accessor_on_non_configurable"
    [.attr (.accessor g s e c), .fields d] = _
  rw [routedCompute {} [.attr (.accessor g s e c), .fields d] Total.r93 (by simp [T.ok])]
  rfl

theorem Field.changed_kind (old : Descriptor) (d : Fields) :
    Execution.Guard.changesKind (Field.attr old).val (Field.desc d).val =
      (d.valid && match old with
        | .data .. => d.accessor
        | .accessor .. => d.data) := by
  rw [Field.attr_val]
  cases old <;> rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.attr_val
#print axioms JsProof.JSCert.Source.Field.as_full
#print axioms JsProof.JSCert.Source.Field.includes_op
#print axioms JsProof.JSCert.Source.Field.includes_iff
#print axioms JsProof.JSCert.Source.Field.flags_op
#print axioms JsProof.JSCert.Source.Field.writes_op
#print axioms JsProof.JSCert.Source.Field.rebinds_op
#print axioms JsProof.JSCert.Source.Field.changed_kind
