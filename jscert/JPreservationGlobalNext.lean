import JPreservationGlobalRead

/-! An object-valued prototype continues the lookup. A null prototype
    ends it. Even a malformed location aliasing null cannot authorize
    a recursive call, because its method guard would require a fault. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


theorem null_value : (F.value_prim_1 F.null_0).val = nullV := by
  change op {} "value_prim" [op {} "null" []] = _
  rw [compute_eq (xs := []) (v := nullV) r322 rfl rfl]
  exact compute_eq r1016 (single_ok (by simp [nullV,T.ok])) rfl

theorem null_impossible (state : StateOK st.val)
    (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop" [nullV,units u]) : False := by
  cases at_spec_object_get_prop d code (quiet rfl) with
  | red_spec_object_get_prop _ _ ptr key m _ slotTest _ =>
    have locEq := (pair_args (unwrap r835 code).2).1
    have guard : op {} "object_method"
        [F.object_get_prop__0.val,st.val,ptr.val,m.val] = yes := slotTest
    rw [locEq] at guard
    obtain ⟨ok,hit⟩ := (method _ _ _ _).mp guard
    have valid : m.val.ok = true := by simp at ok; exact ok.2.2.2
    rw [null_unbound state] at hit
    rw [hit] at valid
    change (T.fault "missing object").ok = true at valid
    simp [T.ok] at valid

theorem prototype_done (state : StateOK st.val)
    (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop_3" [a,units u,nullV]) :
    r.val = getter st.val := by
  cases at_spec_object_get_prop_3 d code (quiet rfl) with
  | red_spec_object_get_prop_3_null =>
    change op {} "dret" [st.val,F.full_descriptor_undef_0.val] = _
    rw [missing_node,emit_ret state]
  | red_spec_object_get_prop_3_not_null _ _ _ k p _ next =>
    obtain ⟨_,textEq,v⟩ := triple (unwrap r838 code).2
    have stop : p.val = nullV := ptr_read v (by simp [nullV,T.ok]) (by intro i h; cases h)
    refine False.elim (null_impossible (u := u) state next ?_)
    change op {} "spec_object_get_prop" [p.val,k.val] = _
    rw [stop,textEq]
    exact node_eq r835 (both_ok (by simp [nullV,T.ok]) (text_clean _))

theorem prototype_next {i : Nat} (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop_3" [a,units u,loc i]) :
    ∃ y : GetRequest, Execution.Derives cfg (.spec st cx y r) ∧
      y.val = .node "spec_object_get_prop" [loc i,units u] := by
  cases at_spec_object_get_prop_3 d code (quiet rfl) with
  | red_spec_object_get_prop_3_null =>
    have eq : (F.value_prim_1 F.null_0).val = loc i := (triple (unwrap r838 code).2).2.2
    rw [null_value] at eq
    cases eq
  | red_spec_object_get_prop_3_not_null _ _ _ k p _ next =>
    obtain ⟨_,textEq,v⟩ := triple (unwrap r838 code).2
    have hop : p.val = loc i := ptr_read v (by simp [loc,T.ok]) (by intro j h; cases h)
    refine ⟨_,next,?_⟩
    change op {} "spec_object_get_prop" [p.val,k.val] = _
    rw [hop,textEq]
    exact node_eq r835 (both_ok (by simp [loc,T.ok]) (text_clean _))

theorem lookup_missing (state : StateOK st.val) (chain : ChainMiss st.val u a)
    (d : Execution.Derives cfg (.spec st cx x r))
    (code : x.val = .node "spec_object_get_prop" [a,units u]) :
    r.val = getter st.val := by
  induction chain generalizing x with
  | root here stop =>
    obtain ⟨_,next,update⟩ := follow state here d code
    rw [stop] at update
    exact prototype_done state next update
  | next here edge rest ih =>
    obtain ⟨_,next,update⟩ := follow state here d code
    rw [edge] at update
    obtain ⟨_,visit,hop⟩ := prototype_next next update
    exact ih visit hop

end JsProof.JSCert.Typed.Invariant.Script.Global
