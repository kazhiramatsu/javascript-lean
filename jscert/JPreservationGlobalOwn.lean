import JPreservationGlobalLayout

/-! Inversion of the default [[GetOwnProperty]] call on a known own entry.
    The string and arguments-object rules are incompatible with this slot. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


variable {d : Option Objects.Descriptor}

theorem own_result (state : StateOK st.val) (run : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_own_prop_2" [a,b,opt T.attr d]) :
    r.val = answer st.val ((d.map T.attr).getD missing) := by
  cases at_spec_object_get_own_prop_2 run code (quiet rfl) with
  | red_spec_object_get_own_prop_2_none =>
    have noneEq := (triple (unwrap r834 code).2).2.2
    have nil : (@F.None_0 .t_attributes).val = absent := node_eq (xs := []) r69 rfl
    rw [nil] at noneEq
    cases d with
    | none =>
      change op {} "dret" [st.val,F.full_descriptor_undef_0.val] = getter st.val
      rw [missing_node,emit_ret state]
    | some desc =>
      exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj noneEq).1)
  | red_spec_object_get_own_prop_2_some_data _ _ _ _ v =>
    have someEq := (triple (unwrap r834 code).2).2.2
    cases d with
    | none => exact False.elim (some_ne_none someEq)
    | some desc =>
      have hit : v.val = .attr desc := singleton (unwrap r70 someEq).2
      change op {} "ret" [st.val,op {} "full_descriptor_some" [v.val]] = answer st.val (.attr desc)
      have good : (T.attr desc).ok = true := by simp [T.ok]
      rw [hit,compute_eq (v := .attr desc) r287 (single_ok good) rfl]
      exact compute_eq r486 (both_ok state.clean good) rfl

theorem opt_clean (entry : Option Objects.Descriptor) : (opt T.attr entry).ok = true := by
  cases entry <;> simp [opt,absent,present,atom,T.ok]

theorem own_selected (state : StateOK st.val) (here : DescriptorAt st.val a u d)
    (run : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_own_prop_1"
      [atom "builtin_get_own_prop_default",a,units u]) :
    r.val = answer st.val ((d.map T.attr).getD missing) := by
  cases at_spec_object_get_own_prop_1 run code (quiet rfl) with
  | red_spec_object_get_own_prop_1_default _ _ ptr key entry _ probe next =>
    obtain ⟨_,locEq,textEq⟩ := triple (unwrap r833 code).2
    have guard : op {} "object_property" [st.val,ptr.val,key.val,entry.val] = yes := probe
    rw [locEq,textEq] at guard
    have hit := ((here.probe entry.val).mp guard).2
    apply own_result (d := d) (a := a) (b := units u) state next
    change op {} "spec_object_get_own_prop_2" [ptr.val,key.val,entry.val] = _
    rw [locEq,textEq,hit]
    exact node_eq r834 (three_ok here.valid (text_clean _) (opt_clean _))
  | red_spec_object_get_own_prop_args_obj =>
    have same := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_args_obj" : String) ≠
      "builtin_get_own_prop_default") (unwrap r131 same).1)
  | red_spec_object_get_own_prop_string =>
    have same := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_string" : String) ≠
      "builtin_get_own_prop_default") (unwrap r133 same).1)

theorem own_known (state : StateOK st.val) (here : DescriptorAt st.val a u d)
    (run : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_own_prop" [a,units u]) :
    r.val = answer st.val ((d.map T.attr).getD missing) := by
  cases at_spec_object_get_own_prop run code (quiet rfl) with
  | red_spec_object_get_own_prop _ _ ptr key m _ slotTest next =>
    obtain ⟨locEq,textEq⟩ := pair_args (unwrap r832 code).2
    have guard : op {} "object_method"
        [F.object_get_own_prop__0.val,st.val,ptr.val,m.val] = yes := slotTest
    have tag : F.object_get_own_prop__0.val = atom "object_get_own_prop_" := node_eq (xs := []) r343 rfl
    rw [locEq,tag] at guard
    have hit : m.val = slot (getObj st.val a) "object_get_own_prop_" :=
      ((method _ _ _ _).mp guard).2
    apply own_selected state here next
    change op {} "spec_object_get_own_prop_1" [m.val,ptr.val,key.val] = _
    rw [locEq,textEq,hit,here.getOwn]
    exact node_eq r833 (three_ok (atom_clean _) here.valid (text_clean _))

theorem own_missing (state : StateOK st.val) (here : Vacant st.val a u)
    (run : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_own_prop" [a,units u]) :
    r.val = getter st.val := own_known state here.toDescriptorAt run code

end JsProof.JSCert.Typed.Invariant.Script.Global
