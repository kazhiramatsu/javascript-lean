import JSitePlainDescriptor

/-! A change of descriptor kind drops the original data. Freezing a
data property, in contrast, may change writability but retains the value.
The string allocation guard fixes the entire object, including own keys. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem swapFree (original changed : E .t_attributes) (ok : original.val.ok = true)
    (split :
      (∃ a : E .t_attributes_data, original = F.attributes_data_of_1 a ∧
        changed = F.attributes_accessor_of_attributes_data_1 a) ∨
      (∃ a : E .t_attributes_accessor, original = F.attributes_accessor_of_1 a ∧
        changed = F.attributes_data_of_attributes_accessor_1 a)) :
    Free changed.val := by
  rcases split with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · have clean := Site.first (Site.inputs "attributes_data_of" [a.val] ok)
    obtain ⟨_,_,e,c,eq⟩ := Stored.typed a.property clean
    apply make_attributes_accessor_of_1
    exact produced (k:="attributes_accessor_of_attributes_data") (xs:=[a.val])
      (y:=.attr (.accessor none none e c)) r90 (by rw [eq]; rfl) trivial
  · have clean := Site.first (Site.inputs "attributes_accessor_of" [a.val] ok)
    obtain ⟨_,_,e,c,eq⟩ := Stored.typed a.property clean
    apply make_attributes_data_of_1
    exact produced (k:="attributes_data_of_attributes_accessor") (xs:=[a.val])
      (y:=.attr (.data .undef false e c)) r101 (by rw [eq]; rfl) trivial

theorem freezeFieldsFree (original changed : E .t_attributes) (ok : original.val.ok = true)
    (split :
      (∃ a : E .t_attributes_data, original = F.attributes_data_of_1 a ∧
        changed = F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 a))
          (F.attributes_data_with_writable_2 a F.false_0) a)) ∨
      (∃ a : E .t_attributes_accessor, original = F.attributes_accessor_of_1 a ∧
        changed = F.attributes_accessor_of_1 a)) (h : Free original.val) :
    Free changed.val := by
  rcases split with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · have clean := Site.first (Site.inputs "attributes_data_of" [a.val] ok)
    obtain ⟨v,w,e,c,eq⟩ := Stored.typed a.property clean
    have data := (expose_attributes_data_of_1 a ok h).1
    apply make_attributes_data_of_1
    refine eitherFree _ _ _ ?_ data
    rw [eq,Free] at data
    let g : Objects.Properties.Fields := {writable := F.false_0.val.bool?}
    have yes : Fields g := by intro _ ev; cases ev
    exact produced (k:="attributes_data_with_writable") (xs:=[a.val,F.false_0.val])
      (y:=.attr (g.merge (.data v w e c))) r105 (by rw [eq]; rfl) (yes.merge data)
  · exact h

theorem boxFree (s : E .t_string) (obj : E .t_object)
    (eq : Execution.canonicalStringBox s obj) (h : Free s.val) : Free obj.val := by
  rw [show obj = Execution.stringBox s from eq]
  unfold Execution.stringBox
  apply make_object_with_primitive_value_2
  · apply make_object_with_get_own_property_2
    · exact make_object_new_2 _ _ (bounded_string _ total_lit13.2)
    · exact assembled (k:="builtin_get_own_prop_string") (xs:=[]) r133 trivial
  · apply make_value_prim_1
    exact produced (k:="prim_string") (xs:=[s.val]) (y:=asVal s.val) r440 rfl h.asValue

end JsProof.JSCert.Typed.NoSymbols
