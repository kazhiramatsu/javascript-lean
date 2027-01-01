import JPreservationLocalPlace

/-!
PutValue delegates to the environment selected by the reference.
The environment response can describe any resulting state or exit,
including a state-changing exception. No assumptions on handlers or
the object path are introduced by this delegation.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

theorem Place.put (h : Place st.val l k) (v : Value st.val x)
    (update : Response cfg st cx
      (.node "spec_env_record_set_mutable_binding" [l,k,x,flag strict]) t) :
    Response cfg st cx (.node "spec_put_value" [reference l k strict,x]) t := by
  have codeEq : (F.spec_env_record_set_mutable_binding_4 h.ptr (F.ref_name_1 (h.ref strict))
      ⟨x,v.typed⟩ (F.ref_strict_1 (h.ref strict))).val =
      .node "spec_env_record_set_mutable_binding" [l,k,x,flag strict] := by
    change op {} _ [l,op {} "ref_name" [reference l k strict],x,
      op {} "ref_strict" [reference l k strict]] = _
    rw [(h.projections strict).2.1,(h.projections strict).2.2]
    exact node_eq r711 (Catch.four_ok h.live_key h.name.clean v.clean (Branch.boolean_clean _))
  constructor
  · obtain ⟨_,o,_,same,_⟩ := update.existsRun
    refine ⟨F.spec_put_value_2 (F.resvalue_ref_1 (h.ref strict)) ⟨x,v.typed⟩,o,?_,same,
      .red_spec_ref_put_value_ref_c h.ptr st cx (h.ref strict) ⟨x,v.typed⟩ o
        (h.base strict) ((update.iff codeEq).mpr same)⟩
    change op {} _ [(F.resvalue_ref_1 (h.ref strict)).val,x] = _
    rw [h.box]
    exact node_eq r855 (both_ok (h.clean _) v.clean)
  · intro term o run code
    cases at_spec_put_value run code (quiet rfl) with
    | red_spec_ref_put_value_value _ _ val _ _ _ =>
      exact False.elim (h.distinct (x := val) (pair_args (unwrap r855 code).2).1)
    | red_spec_ref_put_value_ref_a_1 _ _ r _ _ test _ _
    | red_spec_ref_put_value_ref_a_2 _ _ _ r _ test _ _ =>
      exact False.elim (h.resolved (x := r) (pair_args (unwrap r855 code).2).1 test)
    | red_spec_ref_put_value_ref_b_has_primitive_base _ _ _ r _ _ test _ _ _
    | red_spec_ref_put_value_ref_b_has_not_primitive_base _ _ _ r _ _ test _ _ _ =>
      exact False.elim (h.no_property (x := r) (pair_args (unwrap r855 code).2).1 test)
    | red_spec_ref_put_value_ref_c env _ _ r val _ base child =>
      obtain ⟨refEq,valEq⟩ := pair_args (unwrap r855 code).2
      obtain ⟨address,name,b⟩ := h.matches refEq base
      apply update.force child
      change op {} _ [env.val,(F.ref_name_1 r).val,val.val,(F.ref_strict_1 r).val] = _
      rw [address,name,valEq,b]
      exact node_eq r711 (Catch.four_ok h.live_key h.name.clean v.clean (Branch.boolean_clean _))

theorem Cell.put (h : Cell st.val l d k free old) (strict : Bool) (v : Value st.val x) :
    Response cfg st cx (.node "spec_put_value" [reference l k strict,x])
      (normalOut (storeValue st.val l d k free x) emptyRV) :=
  h.place.put v (h.assign strict v)

end JsProof.JSCert.Typed.Invariant.Local
