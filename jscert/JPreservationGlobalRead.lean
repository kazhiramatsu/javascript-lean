import JPreservationGlobalOwn
import JSiteTyped

/-! The absence of an own descriptor forces the ordinary prototype lookup
    to continue with the same state, receiver key and execution context. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


def Follows (cfg : Input) (st : St) (cx : Ctx) (a : T) (u : KeyText) (r : Getter) : Prop :=
  ∃ x : GetRequest, Execution.Derives cfg (.spec st cx x r) ∧
    x.val = .node "spec_object_get_prop_3" [a,units u,slot (getObj st.val a) "object_proto_"]

theorem follow_missing (here : Vacant st.val a u) (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop_2" [a,units u,getter st.val]) :
    Follows cfg st cx a u r := by
  cases at_spec_object_get_prop_2 d code (quiet rfl) with
  | red_spec_object_get_prop_2_not_undef _ _ _ _ _ v =>
    have wrong : op {} "full_descriptor_some" [v.val] = missing :=
      (read_ret (triple (unwrap r837 code).2).2.2).2
    have good := node_inputs wrong
    obtain ⟨_,attr⟩ := Stored.typed v.property (by simpa using good)
    rw [compute_eq (v := v.val) r287 good rfl,attr] at wrong
    cases wrong
  | red_spec_object_get_prop_2_undef _ t _ ptr k v _ guard next =>
    obtain ⟨locEq,textEq,reply⟩ := triple (unwrap r837 code).2
    have same : t = st := Subtype.ext (read_ret reply).1
    subst t
    have test : op {} "object_proto" [st.val,ptr.val,v.val] = yes := guard
    rw [locEq] at test
    obtain ⟨ok,which⟩ := (proto _ _ _).mp test
    have clean : v.val.ok = true := by simp at ok; exact ok.2.2
    refine ⟨_,next,?_⟩
    change op {} "spec_object_get_prop_3" [ptr.val,k.val,v.val] = _
    rw [locEq,textEq,←which]
    exact node_eq r838 (three_ok here.valid (text_clean _) clean)

theorem follow_default (state : StateOK st.val) (here : Vacant st.val a u)
    (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop_1"
      [atom "builtin_get_prop_default",a,units u]) : Follows cfg st cx a u r := by
  cases at_spec_object_get_prop_1 d code (quiet rfl) with
  | red_spec_object_get_prop_1_default _ _ ptr k first _ read next =>
    obtain ⟨_,locEq,textEq⟩ := triple (unwrap r836 code).2
    have answer : first.val = getter st.val := by
      apply own_missing state here read
      change op {} "spec_object_get_own_prop" [ptr.val,k.val] = _
      rw [locEq,textEq]
      exact node_eq r832 (both_ok here.valid (text_clean _))
    apply follow_missing here next
    change op {} "spec_object_get_prop_2" [ptr.val,k.val,first.val] = _
    rw [locEq,textEq,answer]
    exact node_eq r837 (three_ok here.valid (text_clean _) (answer_clean state))

theorem follow (state : StateOK st.val) (here : Vacant st.val a u)
    (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop" [a,units u]) : Follows cfg st cx a u r := by
  cases at_spec_object_get_prop d code (quiet rfl) with
  | red_spec_object_get_prop _ _ ptr key m _ slotTest next =>
    obtain ⟨locEq,textEq⟩ := pair_args (unwrap r835 code).2
    have guard : op {} "object_method"
        [F.object_get_prop__0.val,st.val,ptr.val,m.val] = yes := slotTest
    have tag : F.object_get_prop__0.val = atom "object_get_prop_" := node_eq (xs := []) r345 rfl
    rw [locEq,tag] at guard
    have hit : m.val = slot (getObj st.val a) "object_get_prop_" :=
      ((method _ _ _ _).mp guard).2
    apply follow_default state here next
    change op {} "spec_object_get_prop_1" [m.val,ptr.val,key.val] = _
    rw [locEq,textEq,hit,here.get]
    exact node_eq r836 (three_ok (atom_clean _) here.valid (text_clean _))

end JsProof.JSCert.Typed.Invariant.Script.Global
