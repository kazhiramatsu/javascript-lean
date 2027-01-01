import JPreservationGlobalEnv
import JExecutionIntro

/-! Positive witnesses for the complete prototype traversal. The use of
    the same concrete state in every ret is intentional. No accessor
    is present on the traversed part of the chain. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


def addressOf (i : Nat) : Ptr := ⟨loc i,.objectId i⟩
def emptyReply (st : St) := F.ret_2 st F.full_descriptor_undef_0

theorem same_reply (state : StateOK st.val) :
    F.dret_2 st F.full_descriptor_undef_0 = emptyReply st := by
  apply Subtype.ext
  change op {} "dret" [st.val,F.full_descriptor_undef_0.val] =
    op {} "ret" [st.val,F.full_descriptor_undef_0.val]
  rw [missing_node,emit_ret state]
  exact (compute_eq (v := getter st.val) r486 (both_ok state.clean missing_clean) rfl).symm

theorem has_method {α : Ty} {m : E (.slot α)} {v : E α} {name tag : String}
    (state : StateOK st.val) (valid : l.val.ok = true)
    (slotName : m.val = atom name) (impl : v.val = atom tag)
    (plain : slot (getObj st.val l.val) name = atom tag) :
    holds (F.object_method_4 m st l v) := by
  change op {} "object_method" [m.val,st.val,l.val,v.val] = yes
  rw [slotName,impl]
  exact (method _ _ _ _).mpr
    ⟨Catch.four_ok (atom_clean _) state.clean valid (atom_clean _),plain.symm⟩

theorem own_exists (cfg : Input) (cx : Ctx) (state : StateOK st.val)
    (here : Vacant st.val l.val u) (name : key.val = units u) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) (emptyReply st)) := by
  apply Execution.Derives.red_spec_object_get_own_prop st cx l key F.builtin_get_own_prop_default_0
  · exact has_method state here.valid (node_eq (xs := []) r343 rfl)
      (node_eq (xs := []) r132 rfl) here.getOwn
  apply Execution.Derives.red_spec_object_get_own_prop_1_default st cx l key F.None_0
  · have noneEq : (@F.None_0 .t_attributes).val = absent := node_eq (xs := []) r69 rfl
    change op {} "object_property" [st.val,l.val,key.val,(@F.None_0 .t_attributes).val] = yes
    rw [name,noneEq]
    exact (here.probe _).mpr
      ⟨Catch.four_ok state.clean here.valid (text_clean _) (atom_clean _),rfl⟩
  rw [←same_reply state]
  exact .red_spec_object_get_own_prop_2_none st cx l key

theorem follow_exists {v : E .t_value}
    (state : StateOK st.val) (here : Vacant st.val l.val u) (name : key.val = units u)
    (protoOK : v.val.ok = true) (edge : v.val = slot (getObj st.val l.val) "object_proto_")
    (next : Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_3_3 l key v) (emptyReply st))) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) (emptyReply st)) := by
  apply Execution.Derives.red_spec_object_get_prop st cx l key F.builtin_get_prop_default_0
  · exact has_method state here.valid (node_eq (xs := []) r345 rfl)
      (node_eq (xs := []) r134 rfl) here.get
  refine .red_spec_object_get_prop_1_default st cx l key (emptyReply st) _
    (own_exists cfg cx state here name) ?_
  refine .red_spec_object_get_prop_2_undef st st cx l key v _ ?_ next
  exact (proto _ _ _).mpr ⟨three_ok state.clean here.valid protoOK,edge⟩

theorem lookup_exists (cfg : Input) (cx : Ctx) (state : StateOK st.val)
    (chain : ChainMiss st.val u a) (name : key.val = units u) (atPtr : l.val = a) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) (emptyReply st)) := by
  induction chain generalizing l with
  | root here stop =>
    rw [←atPtr] at here stop
    apply follow_exists (v := F.value_prim_1 F.null_0) state here name
    · rw [null_value]
      simp [nullV,T.ok]
    · exact null_value.trans stop.symm
    rw [←same_reply state]
    exact .red_spec_object_get_prop_3_null st cx l key
  | @next _ i here edge rest ih =>
    rw [←atPtr] at here edge
    have value : (F.value_object_1 (addressOf i)).val = loc i :=
      ptr_node (x := loc i) (by simp [loc,T.ok])
    apply follow_exists (v := F.value_object_1 (addressOf i)) state here name
    · rw [value]
      simp [loc,T.ok]
    · exact value.trans edge.symm
    exact .red_spec_object_get_prop_3_not_null st cx l key (addressOf i) _ (ih rfl)

end JsProof.JSCert.Typed.Invariant.Script.Global
