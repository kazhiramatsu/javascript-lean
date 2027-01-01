import JRouting
import JProofStore
import JProofControl
import JStatic

/-!
The additional execution guard contains a sequence of typed helper calls.
Check their preconditions independently of the five source projections,
including the input shape required before each slot update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace JsProof.JSCert.Typed.Execution
open Concrete Total

private theorem objectStep {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"compute")) (ok : xs.all T.ok = true)
    (h : IsObj ((compute {} k xs).getD (.fault k))) : IsObj (op {} k xs) := by
  unfold route at r
  simpa [op,ok,r] using h

theorem boxBase :
    IsObj (F.object_new_2 F.prealloc_string_proto_0 F.lit13).val := by
  let p := (show E .t_value from F.prealloc_string_proto_0)
  have good : p.val.ok = true :=
    (total_value_object_1 F.prealloc_string_proto_0 total_prealloc_string_proto_0.2).2
  apply objectStep (k := "object_new") (xs := [p.val,F.lit13.val]) r350
    (by simp only [List.all_cons,List.all_nil,good,total_lit13.2,Bool.and_self])
  exact newOK p.val total_lit13.2

theorem boxMethod :
    IsObj (F.object_with_get_own_property_2
      (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0).val := by
  have m := total_builtin_get_own_prop_string_0.2
  apply objectStep (k := "object_with_get_own_property")
    (xs := [(F.object_new_2 F.prealloc_string_proto_0 F.lit13).val,
      F.builtin_get_own_prop_string_0.val]) r370
    (by simp only [List.all_cons,List.all_nil,boxBase.clean,m,Bool.and_self])
  exact boxBase.slotSet "object_get_own_prop_" m

theorem boxShape {s : E .t_string} (h : s.val.ok = true) : IsObj (stringBox s).val := by
  let v := (show E .t_value from s)
  have good : v.val.ok = true :=
    (total_value_prim_1 _ (total_prim_string_1 s h).2).2
  apply objectStep (k := "object_with_primitive_value")
    (xs := [(F.object_with_get_own_property_2
      (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0).val,v.val]) r372
    (by simp only [List.all_cons,List.all_nil,boxMethod.clean,good,Bool.and_self])
  exact boxMethod.slotSet "object_prim_value_" (v := present v.val) (by simp [present,T.ok,good])

theorem canonical_safe {s o} (h : Safe s) (fresh : canonicalStringBox s o) :
    Safe o ∧ IsObj o.val := by
  rw [fresh]
  exact ⟨safe _ (boxShape h.2).clean, boxShape h.2⟩

end JsProof.JSCert.Typed.Execution
