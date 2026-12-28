import Test262Descriptor
import ObjectDelete

/-! FromPropertyDescriptor on complete ordinary descriptors, ECMA-262
(2025) section 6.2.6.4. The result is an object with fresh writable,
enumerable and configurable data properties even if the corresponding
attributes of the source differ. Getter and setter identities are copied.
An absent half is still represented by a present undefined field. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open Objects.Properties (Field)
open DescriptorScripts (attributes normalObject boolean methodValue V)

def projection (d : Descriptor) : Field → Option V
  | .enumerable => some (boolean d.enumerable)
  | .configurable => some (boolean d.configurable)
  | .value => match d with | .data v .. => some v | _ => none
  | .writable => match d with | .data _ w .. => some (boolean w) | _ => none
  | .getter => match d with | .accessor g .. => some (methodValue g) | _ => none
  | .setter => match d with | .accessor _ s .. => some (methodValue s) | _ => none

theorem field (d : Descriptor) (f : Field) :
    (attributes d).own f.key = (projection d f).map Descriptor.fresh := by
  cases d <;> cases f <;> rfl

theorem field_order (d : Descriptor) :
    (attributes d).creationOrder =
      match d with
      | .data .. => [Field.value.key,Field.writable.key,Field.enumerable.key,Field.configurable.key]
      | .accessor .. => [Field.getter.key,Field.setter.key,Field.enumerable.key,Field.configurable.key] := by
  cases d <;> rfl

theorem data_missing (v : V) (w e c : Bool) :
    (attributes (.data v w e c)).own Field.getter.key = none ∧
    (attributes (.data v w e c)).own Field.setter.key = none := ⟨rfl,rfl⟩

theorem half_absent (g : ObjectId) (e c : Bool) :
    (attributes (.accessor (some g) none e c)).own Field.setter.key =
      some (.fresh .undef) := rfl

variable {S : Type}

theorem delete_field (h : Heap S) (d : Descriptor) (f : Field)
    {v} (has : projection d f = some v) :
    let i := (h.allocate (attributes d)).1
    let t := (h.allocate (attributes d)).2
    let u := t.setNode i ((attributes d).erase f.key)
    Deletion.Removed t i f.key (.normal true,u) ∧
    (u.node i).bind (fun o => o.own f.key) = none ∧
    ∀ j o, h.node j = some o → u.node j = some o := by
  have key : (attributes d).own f.key = some (.fresh v) := by rw [field,has];rfl
  have found := Heap.node_allocate h (attributes d)
  refine ⟨.erase found key rfl,?_,?_⟩
  · rw [Heap.node_setNode found]
    exact Object.own_erase ..
  · intro j o hit
    have ne : j ≠ (h.allocate (attributes d)).1 := by
      intro same
      rw [same,Heap.allocate_fresh] at hit
      cases hit
    rw [Heap.node_setNode_other _ ne]
    exact Heap.allocate_preserves hit _

end JsProof.Test262.DescriptorMirror
