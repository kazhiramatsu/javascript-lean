import JSiteDataLengths

/-!
The single-item Array branch writes index zero before length. A
descriptor-kind change writes a default record before merging the
requested fields. Both proofs pass the *derived* intermediate state
invariant to the second guard, and keep the intermediate and final checks.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t u : State} {l : E .t_object_loc} {k : E .t_string}
  {v : E .t_value} {a d next : E .t_attributes} {f : E .t_descriptor}

theorem ES5Tables.array_single (all : ES5Tables s.val) (hs : StateOK s.val)
    (item : holds (F.object_set_property_5 s l F.lit3
      (F.attributes_data_intro_4 v F.true_0 F.true_0 F.true_0) t))
    (length : holds (F.object_set_property_5 t l F.lit27
      (F.attributes_data_intro_4 (F.JsNumber_of_int_1 F.sym45) F.true_0 F.false_0 F.false_0) u)) :
    (ES5Edit s.val t.val ∧ ES5Edit t.val u.val ∧ ES5Edit s.val u.val) ↔ Value s.val v.val := by
  constructor
  · exact fun edits => (all.data_guard_iff hs item).mp edits.1
  intro value
  have first := (all.data_guard_iff hs item).mpr value
  have second := first.tables.number_data first.state length
  exact ⟨first,second,first.compose second⟩

theorem ES5Tables.define_twice (all : ES5Tables s.val) (hs : StateOK s.val)
    (fields : Answer s.val .t_descriptor f.val)
    (change : (∃ x : E .t_attributes_data,
      a = F.attributes_data_of_1 x ∧ d = F.attributes_accessor_of_attributes_data_1 x) ∨
      (∃ x : E .t_attributes_accessor,
        a = F.attributes_accessor_of_1 x ∧ d = F.attributes_data_of_attributes_accessor_1 x))
    (reset : holds (F.object_set_property_5 s l k d t))
    (merge : next = F.attributes_update_2 d f)
    (write : holds (F.object_set_property_5 t l k next u)) :
    ES5Edit s.val t.val ∧ ES5Edit t.val u.val ∧ ES5Edit s.val u.val := by
  have first := all.define_change hs change reset
  have saved := ((all.set_guard_iff hs reset).mp first).later first.later
  have second := first.tables.define_write first.state saved (fields.later first.later) merge write
  exact ⟨first,second,first.compose second⟩

end JsProof.JSCert.Typed.Invariant
