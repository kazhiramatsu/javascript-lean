import JSiteDataMake

/-!
The three writing branches of DefineOwnProperty. Only payload safety
is asserted here. The caller still supplies the ordinary reduction
premises, including configurability and descriptor-kind guards.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {k : E .t_string}
  {d old : E .t_attributes} {f : E .t_descriptor}

theorem ES5Attr.of_data_eq {x : E .t_attributes_data}
    (ok : (F.attributes_data_of_1 x).val.ok = true) : (F.attributes_data_of_1 x).val = x.val :=
  compute_eq (xs:=[x.val]) r100 (Site.inputs "attributes_data_of" [x.val] ok) rfl

theorem ES5Attr.of_accessor_eq {y : E .t_attributes_accessor}
    (ok : (F.attributes_accessor_of_1 y).val.ok = true) : (F.attributes_accessor_of_1 y).val = y.val :=
  compute_eq (xs:=[y.val]) r89 (Site.inputs "attributes_accessor_of" [y.val] ok) rfl

theorem ES5Attr.reset_accessor {before : T} {x : E .t_attributes_data}
    (ok : (F.attributes_accessor_of_attributes_data_1 x).val.ok = true) :
    ES5Attr before (F.attributes_accessor_of_attributes_data_1 x).val := by
  have args := Site.inputs "attributes_accessor_of_attributes_data" [x.val] ok
  obtain ⟨v,w,e,c,eq⟩ := Stored.typed x.property (Site.first args)
  refine ⟨.accessor none none e c,compute_eq (xs:=[x.val]) r90 args ?_,?_⟩
  · rw [eq]; rfl
  · exact ⟨trivial,trivial⟩

theorem ES5Attr.reset_data {before : T} {x : E .t_attributes_accessor}
    (ok : (F.attributes_data_of_attributes_accessor_1 x).val.ok = true) :
    ES5Attr before (F.attributes_data_of_attributes_accessor_1 x).val := by
  have args := Site.inputs "attributes_data_of_attributes_accessor" [x.val] ok
  obtain ⟨g,w,e,c,eq⟩ := Stored.typed x.property (Site.first args)
  refine ⟨.data .undef false e c,compute_eq (xs:=[x.val]) r101 args ?_,?_⟩
  · rw [eq]; rfl
  · exact Value.primitive Primitive.undef

theorem guard_attribute (h : holds (F.object_set_property_5 s l k d t)) : d.val.ok = true :=
  Site.first (Site.rest (Site.rest (Site.rest
    (Site.inputs "object_set_property" [s.val,l.val,k.val,d.val,t.val] (Site.positive h)))))

theorem ES5Tables.define_new (all : ES5Tables s.val) (hs : StateOK s.val)
    (fields : Answer s.val .t_descriptor f.val)
    (make : d = choose (α := E .t_attributes)
      (holds (F.descriptor_is_generic_1 f) ∨ holds (F.descriptor_is_data_1 f))
      (F.attributes_data_of_descriptor_1 f) (F.attributes_accessor_of_descriptor_1 f))
    (h : holds (F.object_set_property_5 s l k d t)) : ES5Edit s.val t.val :=
  (all.set_guard_iff hs h).mpr (make.symm ▸ fields.introduced)

theorem ES5Tables.define_change (all : ES5Tables s.val) (hs : StateOK s.val)
    (make : (∃ x : E .t_attributes_data,
      old = F.attributes_data_of_1 x ∧ d = F.attributes_accessor_of_attributes_data_1 x) ∨
      (∃ x : E .t_attributes_accessor,
        old = F.attributes_accessor_of_1 x ∧ d = F.attributes_data_of_attributes_accessor_1 x))
    (h : holds (F.object_set_property_5 s l k d t)) : ES5Edit s.val t.val := by
  apply (all.set_guard_iff hs h).mpr
  have ok := guard_attribute h
  rcases make with ⟨x,_,rfl⟩ | ⟨x,_,rfl⟩
  · have eq := ES5Attr.of_accessor_eq ok
    rw [eq] at ok ⊢
    exact ES5Attr.reset_accessor ok
  · have eq := ES5Attr.of_data_eq ok
    rw [eq] at ok ⊢
    exact ES5Attr.reset_data ok

theorem ES5Tables.define_write (all : ES5Tables s.val) (hs : StateOK s.val)
    (saved : ES5Attr s.val old.val) (fields : Answer s.val .t_descriptor f.val)
    (make : d = F.attributes_update_2 old f)
    (h : holds (F.object_set_property_5 s l k d t)) : ES5Edit s.val t.val :=
  (all.set_guard_iff hs h).mpr (make.symm ▸ saved.updated fields)

end JsProof.JSCert.Typed.Invariant
