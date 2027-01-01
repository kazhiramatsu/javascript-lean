import JPreservationPropertyPut
import JSourceFieldsHead

/-!
JsCommon.attributes_data_update / descriptor_contains, specialized
to [[Put]]'s descriptor with only [[Value]] present. The equality here
is represented SameValue, not JavaScript's strict equality.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)


def edit (v : Objects.Value) : Fields := {value := some v}

theorem patch_eq (eq : val.val = .val item) : patch val = Field.desc (edit item) := by
  apply Subtype.ext
  change op {} "descriptor_intro" [op {} "Some" [val.val],op {} "None" [],
    op {} "None" [],op {} "None" [],op {} "None" [],op {} "None" []] = .fields (edit item)
  have noneEq : op {} "None" [] = absent := node_eq (xs := []) r69 rfl
  have someEq : op {} "Some" [.val item] = present (.val item) :=
    node_eq r70 (single_ok (by simp [T.ok]))
  rw [eq,someEq,noneEq]
  exact compute_eq r160 (by simp [present,absent,atom,T.ok]) rfl

theorem contains :
    holds (F.descriptor_contains_2 (Field.attr (.data base w enum conf)) (Field.desc (edit item))) ↔
      base = item := by
  rw [Field.includes_iff]
  simp [Field.contains,Fields.full,edit,covers]

theorem is_data (item : Objects.Value) :
    holds (F.descriptor_is_data_1 (Field.desc (edit item))) :=
  compute_eq (xs := [.fields (edit item)]) r164 (single_ok (by simp [T.ok])) rfl

theorem not_generic (item : Objects.Value) :
    ¬ holds (F.descriptor_is_generic_1 (Field.desc (edit item))) := by
  change op {} "descriptor_is_generic" [.fields (edit item)] ≠ yes
  rw [compute_eq (v := no) r165 (single_ok (by simp [T.ok])) rfl]
  intro bad; cases bad

theorem not_accessor (item : Objects.Value) :
    ¬ holds (F.descriptor_is_accessor_1 (Field.desc (edit item))) := by
  change op {} "descriptor_is_accessor" [.fields (edit item)] ≠ yes
  rw [compute_eq (v := no) r163 (single_ok (by simp [T.ok])) rfl]
  intro bad; cases bad

theorem no_switch :
    Execution.Guard.changesKind (.attr (.data base w enum conf)) (.fields (edit item)) = false :=
  rfl

theorem keep_flags : ¬ holds (F.attributes_change_enumerable_on_non_configurable_2
    (Field.attr (.data base w enum conf)) (Field.desc (edit item))) := by
  rw [holds,Field.flags_op]
  cases conf <;> intro bad <;> cases bad

theorem may_write : ¬ holds (F.attributes_change_data_on_non_configurable_2
    (Field.data base true enum conf) (Field.desc (edit item))) := by
  rw [holds,Field.writes_op]
  cases conf <;> intro bad <;> cases bad

theorem merge :
    F.attributes_update_2 (Field.attr (.data base w enum conf)) (Field.desc (edit item)) =
      HeapReplay.attribute (.data item w enum conf) := by
  apply Subtype.ext
  change op {} "attributes_update" [(Field.attr (.data base w enum conf)).val,
    .fields (edit item)] = _
  rw [Field.attr_val]
  exact compute_eq r109 (both_ok (by simp [T.ok]) (by simp [T.ok])) rfl

theorem data_value (a : E .t_attributes_data)
    (raw : (F.attributes_data_of_1 a).val = .attr (.data base w enum conf)) :
    a = Field.data base w enum conf := by
  apply exact_data
  rw [raw]
  exact compute_eq r287 (single_ok (by simp [T.ok])) rfl

end JsProof.JSCert.Typed.Invariant.Property
