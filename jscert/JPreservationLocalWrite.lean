import JPreservationLocalRead

/-! Both modes of SetMutableBinding overwrite an existing mutable
    binding, preserving the mutability bit and the caller's scope.
    The post-store is forced even for derivations with unknown output. -/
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

theorem Cell.assign_final (h : Cell st.val l d k free old) (v : Value st.val x)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_set_mutable_binding_1"
      [l,k,x,flag strict,envDecl d]) :
    out.val = normalOut (storeValue st.val l d k free x) emptyRV := by
  cases at_spec_env_record_set_mutable_binding_1 run input (quiet rfl) with
  | red_spec_env_record_set_mutable_binding_1_decl_mutable _ mu _ _ ptr name val _ _ _ read _ next =>
    obtain ⟨addr,keyEq,dataEq,_,entry⟩ := Catch.quint (unwrap r712 input).2
    have chosen := (h.components keyEq entry read).1
    have hs := (h.install h.name free v).state
    apply returns hs .empty next
    change op {} "spec_returns" [op {} "out_void" [
      op {} "env_record_write_decl_env" [st.val,ptr.val,name.val,mu.val,val.val]]] = _
    rw [addr,keyEq,chosen,dataEq,h.write_eq h.name (mode_valid free) v]
    rw [show op {} "out_void" [set st.val l d k (mode free) x] = _ from Catch.void_eq hs]
    exact node_eq r856 (single_ok (Outcome.clean (.terminated hs (.normal .empty))))
  | red_spec_env_record_set_mutable_binding_1_decl_non_mutable _ mu _ _ _ _ _ _ _ _ read guard _ =>
    obtain ⟨_,keyEq,_,_,entry⟩ := Catch.quint (unwrap r712 input).2
    have chosen := (h.components keyEq entry read).1
    exact False.elim (guard (show op {} "mutability_is_mutable" [mu.val] = yes from
      by rw [chosen]; exact writable free))
  | red_spec_env_record_set_mutable_binding_1_object =>
    exact False.elim (Catch.decl_ne_object (Catch.quint (unwrap r712 input).2).2.2.2.2)

theorem Cell.assign (h : Cell st.val l d k free old) (strict : Bool) (v : Value st.val x) :
    Response cfg st cx (.node "spec_env_record_set_mutable_binding" [l,k,x,flag strict])
      (normalOut (storeValue st.val l d k free x) emptyRV) := by
  constructor
  · let val : E .t_value := ⟨x,v.typed⟩
    let update := F.env_record_write_decl_env_5 st h.whereAt h.key (marker free) val
    refine ⟨F.spec_env_record_set_mutable_binding_4 h.whereAt h.key val (Branch.bit strict),
      F.out_void_1 update, node_eq r711 (Catch.four_ok (h.state.env_clean h.live)
        h.name.clean v.clean (Primitive.clean (.boolean _))),?_,
      .red_spec_env_record_set_mutable_binding _ _ _ _ _ _ _ _ h.presence
        (.red_spec_env_record_set_mutable_binding_1_decl_mutable h.data (marker free)
          _ _ _ _ _ _ _ _ h.binds (writable free) (.red_spec_returns _ _ _))⟩
    change op {} "out_void" [op {} "env_record_write_decl_env" [st.val,l,k,mode free,x]] = _
    rw [h.write_eq h.name (mode_valid free) v]
    exact Catch.void_eq (h.install h.name free v).state
  · intro term o run input
    cases at_spec_env_record_set_mutable_binding run input (quiet rfl) with
    | red_spec_env_record_set_mutable_binding _ _ env name data b _ record guard child =>
      obtain ⟨whereEq,keyEq,valueEq,bitEq⟩ := Catch.quad (unwrap r711 input).2
      have found := Catch.read_env guard
      rw [whereEq,h.hit] at found
      apply h.assign_final (strict := strict) v child
      change op {} _ [env.val,name.val,data.val,b.val,record.val] = _
      rw [whereEq,keyEq,valueEq,bitEq,found]
      exact node_eq r712 (Catch.five_ok (h.state.env_clean h.live) h.name.clean v.clean
        (Primitive.clean (.boolean _)) (Catch.decl_clean h.bindings.valid.1))

theorem Cell.post_typed (h : Cell s l d k free old) (hs : Has .t_state s) (v : Value s x) :
    Has .t_state (storeValue s l d k free x) :=
  h.write_typed hs h.name (mode_typed free) (mode_valid free) v

theorem Cell.changed (h : Cell s l d k free old) (ne : x ≠ old) :
    storeValue s l d k free x ≠ s := by
  intro same
  have found : getKey ((storeValue s l d k free x).atN 1) l = envDecl (table d k free x) :=
    (h.edited k (mode free) x).written
  rw [same,h.hit] at found
  have opts := singleton (T.node.inj found).2
  have sameValue := h.value_at.symm
  rw [opts,table,getKey_put] at sameValue
  exact ne (pair_args (T.node.inj sameValue).2).2.symm

end JsProof.JSCert.Typed.Invariant.Local
