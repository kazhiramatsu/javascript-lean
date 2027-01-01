import JPreservationGlobalWitness

/-!
JsPrettyRules.v checks the name "arguments" even during global binding
instantiation. Its absence follows from the two concrete records in
JsInit and the prototype edge from the global object to Object.prototype.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


def arguments : KeyText := [97,114,103,117,109,101,110,116,115]
def globalLoc := F.env_loc_global_env_record_0
def notFound (st : St) := F.out_ter_2 st F.false_0

theorem location : globalLoc.val = globalEnv := compute_eq (xs := []) r178 rfl rfl

theorem spelling : F.lit19.val = units arguments := by
  apply (T.beq_iff _ _).mp
  decide +kernel

theorem notFound_result (state : StateOK st.val) :
    (notFound st).val = normalOut st.val no := bit_out (b := false) state false_bit

theorem has_exists (cfg : Input) (cx : Ctx) (state : StateOK st.val)
    (chain : ChainMiss st.val u l.val) (dispatch : OrdinaryHas st.val l.val)
    (name : key.val = units u) :
    Execution.Derives cfg (.expr st cx (F.spec_object_has_prop_2 l key) (notFound st)) := by
  apply Execution.Derives.red_spec_object_has_prop st cx l key F.builtin_has_prop_default_0
  · exact has_method state chain.here.valid (node_eq (xs := []) r347 rfl)
      (node_eq (xs := []) r137 rfl) dispatch
  refine .red_spec_object_has_prop_1_default st cx l key (emptyReply st) _
    (lookup_exists cfg cx state chain name rfl) ?_
  refine .red_spec_object_has_prop_2 st st cx F.full_descriptor_undef_0 F.false_0 ?_
  unfold choose
  rw [ite_eq_left rfl]

theorem identifier_exists (cfg : Input) (cx : Ctx) (state : StateOK st.val)
    (chain : ChainMiss st.val u (loc 21)) (dispatch : OrdinaryHas st.val (loc 21))
    (name : key.val = units u) :
    Execution.Derives cfg (.expr st cx (F.spec_env_record_has_binding_2 globalLoc key)
      (notFound st)) := by
  apply Execution.Derives.red_spec_env_record_has_binding st cx globalLoc key _
    (F.env_record_object_2 (addressOf 21) F.false_0)
  · change op {} "env_record_binds"
      [st.val,globalLoc.val,op {} "env_record_object" [loc 21,F.false_0.val]] = yes
    rw [location,false_bit,node_eq r181 (both_ok chain.here.valid (by simp [no,flag,T.ok]))]
    exact Catch.reads_env state globalEnv_clean globalRecord_clean state.global
  exact .red_spec_env_record_has_binding_1_object st cx globalLoc key (addressOf 21)
    F.false_0 _ (has_exists (l := addressOf 21) cfg cx state chain dispatch name)

def checkKey (k : KeyText) (proto obj : T) : Bool :=
  (slot obj "object_get_own_prop_" == atom "builtin_get_own_prop_default") &&
  (slot obj "object_get_prop_" == atom "builtin_get_prop_default") &&
  (slot obj "object_proto_" == proto) &&
  match obj.atN 0 with
  | .obj o => (o.own (.string k)).isNone
  | _ => false

theorem read_key {i : Nat} (checked : checkKey u p (getObj s (loc i)) = true) :
    Vacant s (loc i) u ∧ slot (getObj s (loc i)) "object_proto_" = p := by
  simp only [checkKey,Bool.and_eq_true,T.beq_iff] at checked
  obtain ⟨⟨⟨own,get⟩,edge⟩,live⟩ := checked
  refine ⟨⟨⟨by simp [loc,T.ok],?_,own⟩,get⟩,edge⟩
  cases h : (getObj s (loc i)).atN 0 <;> rw [h] at live <;>
    first | contradiction | exact ⟨_,rfl,Option.isNone_iff_eq_none.mp live⟩

theorem initial_checks :
    (checkKey arguments (loc 61) (getObj initial (loc 21)) &&
     checkKey arguments nullV (getObj initial (loc 61)) &&
     (slot (getObj initial (loc 21)) "object_has_prop_" == atom "builtin_has_prop_default"))
      = true := by
  decide +kernel

theorem initial_miss :
    ChainMiss F.state_initial_0.val arguments (loc 21) ∧
    OrdinaryHas F.state_initial_0.val (loc 21) := by
  rw [state_projection]
  have checks := initial_checks
  simp only [Bool.and_eq_true,T.beq_iff] at checks
  obtain ⟨here,first⟩ := read_key checks.1.1
  obtain ⟨base,last⟩ := read_key checks.1.2
  exact ⟨.next here first (.root base last),checks.2⟩

end JsProof.JSCert.Typed.Invariant.Script.Global
