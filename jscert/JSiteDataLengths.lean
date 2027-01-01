import JSiteDataSupply

/-!
Array, bind, and String lengths pass through both primitive coercions.
The successful positive guard supplies all definedness requirements.
For error messages the required extra condition is Name, including
representability as well as the code-unit bound.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {k x : E .t_string}
  {n : E .t_number} {w e c : E .t_bool} {before : T}

theorem number_payload (ok : (F.value_prim_1 (F.prim_number_1 n)).val.ok = true) :
    Value before (F.value_prim_1 (F.prim_number_1 n)).val := by
  have arg := Site.inputs "value_prim" [(F.prim_number_1 n).val] ok
  have arg' := Site.inputs "prim_number" [n.val] (Site.first arg)
  obtain ⟨z,eq⟩ := Stored.typed n.property (Site.first arg')
  have inside : (F.prim_number_1 n).val = num z :=
    compute_eq (xs:=[n.val]) r439 arg' (by rw [eq]; rfl)
  have outside : (F.value_prim_1 (F.prim_number_1 n)).val = num z :=
    compute_eq (xs:=[(F.prim_number_1 n).val]) r1016 arg (by rw [inside]; rfl)
  rw [outside]
  exact .primitive (.number z)

theorem string_payload (ok : (F.value_prim_1 (F.prim_string_1 x)).val.ok = true) :
    Value before (F.value_prim_1 (F.prim_string_1 x)).val ↔ Name x.val := by
  have arg := Site.inputs "value_prim" [(F.prim_string_1 x).val] ok
  have arg' := Site.inputs "prim_string" [x.val] (Site.first arg)
  obtain ⟨u,eq⟩ := Stored.typed x.property (Site.first arg')
  have inside : (F.prim_string_1 x).val = units u :=
    compute_eq (xs:=[x.val]) r440 arg' (by rw [eq]; rfl)
  have outside : (F.value_prim_1 (F.prim_string_1 x)).val = units u :=
    compute_eq (xs:=[(F.prim_string_1 x).val]) r1016 arg (by rw [inside]; rfl)
  rw [outside,eq]
  constructor
  · intro h
    cases h with | primitive p => cases p with | string _ good => exact ⟨_,rfl,good⟩
  · rintro ⟨y,ey,good⟩
    rw [ey]
    exact .primitive (.string y good)

theorem ES5Tables.number_data (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_4 n w e c) t)) :
    ES5Edit s.val t.val :=
  (all.data_guard_iff hs h).mpr (number_payload (data_input_clean h))

theorem ES5Tables.number_constant (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_constant_1 n) t)) :
    ES5Edit s.val t.val :=
  (all.constant_guard_iff hs h).mpr (number_payload (constant_input_clean h))

theorem ES5Tables.string_data_iff (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_set_property_5 s l k (F.attributes_data_intro_4 x w e c) t)) :
    ES5Edit s.val t.val ↔ Name x.val :=
  (all.data_guard_iff hs h).trans (string_payload (data_input_clean h))

end JsProof.JSCert.Typed.Invariant
