import JSiteDataFields

/-!
The concrete F operators include two implicit coercions from the data and
accessor record types. Both copy the payload unchanged, even before the
complete record enters the object table.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Objects.Properties
variable {s : T} {x : E .t_attributes_data} {y : E .t_attributes_accessor}
  {a : E .t_attributes} {f : E .t_descriptor}

theorem ES5Attr.data_of (h : ES5Attr s x.val) :
    ES5Attr s (F.attributes_data_of_1 x).val := by
  obtain ⟨d,eq,safe⟩ := h
  refine ⟨d,?_,safe⟩
  change op {} "attributes_data_of" [x.val] = _
  rw [eq]
  exact compute_eq r100 (by simp [T.ok]) rfl

theorem ES5Attr.accessor_of (h : ES5Attr s y.val) :
    ES5Attr s (F.attributes_accessor_of_1 y).val := by
  obtain ⟨d,eq,safe⟩ := h
  refine ⟨d,?_,safe⟩
  change op {} "attributes_accessor_of" [y.val] = _
  rw [eq]
  exact compute_eq r89 (by simp [T.ok]) rfl

theorem Answer.data_attribute (h : Answer s .t_descriptor f.val) :
    ES5Attr s (F.attributes_data_of_descriptor_1 f).val := by
  generalize e : f.val = arg at h
  cases h with
  | descriptor hf =>
    change ES5Attr s (op {} "attributes_data_of_descriptor" [f.val])
    rw [e]
    exact ⟨_,compute_eq r102 (by simp [T.ok]) rfl,hf.without_accessors.complete⟩

theorem Answer.accessor_attribute (h : Answer s .t_descriptor f.val) :
    ES5Attr s (F.attributes_accessor_of_descriptor_1 f).val := by
  generalize e : f.val = arg at h
  cases h with
  | @descriptor fields hf =>
    change ES5Attr s (op {} "attributes_accessor_of_descriptor" [f.val])
    rw [e]
    refine ⟨.accessor (fields.getter.getD none) (fields.setter.getD none)
      (fields.enumerable.getD false) (fields.configurable.getD false),compute_eq r91 (by simp [T.ok]) rfl,?_⟩
    exact ⟨hf.getter_default (g:=none) trivial,hf.setter_default (w:=none) trivial⟩

theorem Answer.introduced (h : Answer s .t_descriptor f.val) :
    ES5Attr s (choose (α := E .t_attributes)
      (holds (F.descriptor_is_generic_1 f) ∨ holds (F.descriptor_is_data_1 f))
      (F.attributes_data_of_descriptor_1 f) (F.attributes_accessor_of_descriptor_1 f)).val := by
  unfold choose
  split
  · exact h.data_attribute.data_of
  · exact h.accessor_attribute.accessor_of

theorem ES5Attr.updated (old : ES5Attr s a.val) (fields : Answer s .t_descriptor f.val) :
    ES5Attr s (F.attributes_update_2 a f).val := by
  obtain ⟨d,ea,safe⟩ := old
  generalize e : f.val = arg at fields
  cases fields with
  | @descriptor p hf =>
    change ES5Attr s (op {} "attributes_update" [a.val,f.val])
    rw [ea,e]
    let patch := if (Fields.full d).data then {p with getter:=none,setter:=none}
                 else {p with value:=none,writable:=none}
    have hp : FieldsOK s patch := by
      unfold patch
      split
      · exact hf.without_accessors
      · exact hf.without_data
    exact ⟨patch.merge d,compute_eq r109 (by simp [T.ok]) rfl,hp.merge safe⟩

end JsProof.JSCert.Typed.Invariant
