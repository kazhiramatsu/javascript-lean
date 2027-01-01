import JSiteDataDefine

/-!
Ordinary and constant data properties. Successful guards guarantee typed
conversion succeeded. They do not imply that an arbitrary supplied v is
itself an ES5 Value. This is the exact remaining precondition.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {k : E .t_string}
  {v : E .t_value} {w e c : E .t_bool} {before : T}

theorem ES5Attr.intro_iff (ok : (F.attributes_data_intro_4 v w e c).val.ok = true) :
    ES5Attr before (F.attributes_data_intro_4 v w e c).val ↔ Value before v.val := by
  have args := Site.inputs "attributes_data_intro" [v.val,w.val,e.val,c.val] ok
  obtain ⟨u,ev⟩ := Stored.typed v.property (Site.first args)
  have eq : (F.attributes_data_intro_4 v w e c).val =
      .attr (.data u (w.val == yes) (e.val == yes) (c.val == yes)) :=
    compute_eq (xs:=[v.val,w.val,e.val,c.val]) r97 args (by rw [ev]; rfl)
  rw [eq,ES5Attr.attr,ev]
  rfl

theorem ES5Attr.constant_iff (ok : (F.attributes_data_intro_constant_1 v).val.ok = true) :
    ES5Attr before (F.attributes_data_intro_constant_1 v).val ↔ Value before v.val := by
  have args := Site.inputs "attributes_data_intro_constant" [v.val] ok
  obtain ⟨u,ev⟩ := Stored.typed v.property (Site.first args)
  have eq : (F.attributes_data_intro_constant_1 v).val = .attr (.data u false false false) :=
    compute_eq (xs:=[v.val]) r99 args (by rw [ev]; rfl)
  rw [eq,ES5Attr.attr,ev]
  rfl

theorem ES5Tables.data_guard_iff (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_4 v w e c) t)) :
    ES5Edit s.val t.val ↔ Value s.val v.val := by
  have ok := guard_attribute h
  have eq := ES5Attr.of_data_eq ok
  rw [all.set_guard_iff hs h,eq]
  rw [eq] at ok
  exact ES5Attr.intro_iff ok

theorem ES5Tables.constant_guard_iff (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_constant_1 v) t)) :
    ES5Edit s.val t.val ↔ Value s.val v.val := by
  have ok := guard_attribute h
  have eq := ES5Attr.of_data_eq ok
  rw [all.set_guard_iff hs h,eq]
  rw [eq] at ok
  exact ES5Attr.constant_iff ok

theorem data_input_clean
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_4 v w e c) t)) : v.val.ok = true := by
  have ok := guard_attribute h
  rw [ES5Attr.of_data_eq ok] at ok
  exact Site.first (Site.inputs "attributes_data_intro" [v.val,w.val,e.val,c.val] ok)

theorem constant_input_clean
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_constant_1 v) t)) :
    v.val.ok = true := by
  have ok := guard_attribute h
  rw [ES5Attr.of_data_eq ok] at ok
  exact Site.first (Site.inputs "attributes_data_intro_constant" [v.val] ok)

end JsProof.JSCert.Typed.Invariant
