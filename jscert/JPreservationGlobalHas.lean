import JPreservationGlobalNext

/-! [[HasProperty]] returns false after walking an ordinary chain with
    no descriptor. The full descriptor is checked before producing the
    expression outcome. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


def OrdinaryHas (s l : T) := slot (getObj s l) "object_has_prop_" = atom "builtin_has_prop_default"

theorem bit_out {v : Bit} {b : Bool} (state : StateOK st.val) (h : v.val = flag b) :
    (F.out_ter_2 st v).val = normalOut st.val (flag b) := by
  change op {} "out_ter" [st.val,op {} "res_normal"
    [op {} "resvalue_value" [op {} "value_prim" [op {} "prim_bool" [v.val]]]]] = _
  rw [h,Branch.to_value]
  exact emit_value (v := flag b) state (.primitive (.boolean b))

theorem false_bit : F.false_0.val = no := compute_eq (xs := []) r286 rfl rfl

theorem has_result (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_object_has_prop_2" [getter st.val]) :
    o.val = normalOut st.val no := by
  cases at_spec_object_has_prop_2 run code (quiet rfl) with
  | red_spec_object_has_prop_2 _ t _ v bit picked =>
    obtain ⟨store,desc⟩ := read_ret (singleton (unwrap r843 code).2)
    have same : t = st := Subtype.ext store
    have missing : v = F.full_descriptor_undef_0 := Subtype.ext (desc.trans missing_node.symm)
    subst t
    rw [picked,missing]
    unfold choose
    rw [ite_eq_left rfl]
    exact bit_out (b := false) state false_bit

theorem has_default (state : StateOK st.val) (chain : ChainMiss st.val u a)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_object_has_prop_1"
      [atom "builtin_has_prop_default",a,units u]) :
    o.val = normalOut st.val no := by
  cases at_spec_object_has_prop_1 run code (quiet rfl) with
  | red_spec_object_has_prop_1_default _ _ ptr k first _ read next =>
    obtain ⟨_,locEq,textEq⟩ := triple (unwrap r842 code).2
    have answer : first.val = getter st.val := by
      apply lookup_missing state chain read
      change op {} "spec_object_get_prop" [ptr.val,k.val] = _
      rw [locEq,textEq]
      exact node_eq r835 (both_ok chain.here.valid (text_clean _))
    apply has_result state next
    change op {} "spec_object_has_prop_2" [first.val] = _
    rw [answer]
    exact node_eq r843 (single_ok (answer_clean state))

theorem has_missing (state : StateOK st.val) (chain : ChainMiss st.val u a)
    (dispatch : OrdinaryHas st.val a) (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_object_has_prop" [a,units u]) :
    o.val = normalOut st.val no := by
  cases at_spec_object_has_prop run code (quiet rfl) with
  | red_spec_object_has_prop _ _ ptr k h _ slotTest next =>
    obtain ⟨locEq,textEq⟩ := pair_args (unwrap r841 code).2
    have guard : op {} "object_method"
        [F.object_has_prop__0.val,st.val,ptr.val,h.val] = yes := slotTest
    have tag : F.object_has_prop__0.val = atom "object_has_prop_" := node_eq (xs := []) r347 rfl
    rw [locEq,tag] at guard
    have hit : h.val = atom "builtin_has_prop_default" := ((method _ _ _ _).mp guard).2.trans dispatch
    apply has_default state chain next
    change op {} "spec_object_has_prop_1" [h.val,ptr.val,k.val] = _
    rw [locEq,textEq,hit]
    exact node_eq r842 (three_ok (atom_clean _) chain.here.valid (text_clean _))

end JsProof.JSCert.Typed.Invariant.Script.Global
