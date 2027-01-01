import JPreservationGlobalHas
import JPreservationBindOps

/-! The global environment is an object environment. Its identifier
    probe delegates to [[HasProperty]] on the global object. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


theorem object_binding (state : StateOK st.val) (chain : ChainMiss st.val u (loc 21))
    (dispatch : OrdinaryHas st.val (loc 21)) (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_env_record_has_binding_1"
      [globalEnv,units u,envObj (loc 21) no]) :
    o.val = normalOut st.val no := by
  cases at_spec_env_record_has_binding_1 run code (quiet rfl) with
  | red_spec_env_record_has_binding_1_decl =>
    have hit := (triple (unwrap r707 code).2).2.2
    exact False.elim ((by decide : ("env_record_decl" : String) ≠
      "env_record_object") (unwrap r180 hit).1)
  | red_spec_env_record_has_binding_1_object _ _ _ k ptr _ _ next =>
    obtain ⟨_,keyEq,hit⟩ := triple (unwrap r707 code).2
    have locEq := (pair_args (unwrap r181 hit).2).1
    apply has_missing state chain dispatch next
    change op {} "spec_object_has_prop" [ptr.val,k.val] = _
    rw [locEq,keyEq]
    exact node_eq r841 (both_ok chain.here.valid (text_clean _))

theorem globalEnv_clean : globalEnv.ok = true := by simp [globalEnv,T.ok]
theorem globalRecord_clean : (envObj (loc 21) no).ok = true := by
  simp [envObj,no,loc,flag,T.ok]

theorem identifier_missing (state : StateOK st.val) (chain : ChainMiss st.val u (loc 21))
    (dispatch : OrdinaryHas st.val (loc 21)) (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_env_record_has_binding" [globalEnv,units u]) :
    o.val = normalOut st.val no := by
  cases at_spec_env_record_has_binding run code (quiet rfl) with
  | red_spec_env_record_has_binding _ _ env k _ record test next =>
    obtain ⟨envEq,keyEq⟩ := pair_args (unwrap r706 code).2
    have guard : op {} "env_record_binds" [st.val,env.val,record.val] = yes := test
    rw [envEq] at guard
    have hit := (Catch.read_env guard).trans state.global
    apply object_binding state chain dispatch next
    change op {} "spec_env_record_has_binding_1" [env.val,k.val,record.val] = _
    rw [envEq,keyEq,hit]
    exact node_eq r707 (three_ok globalEnv_clean (text_clean _) globalRecord_clean)

end JsProof.JSCert.Typed.Invariant.Script.Global
