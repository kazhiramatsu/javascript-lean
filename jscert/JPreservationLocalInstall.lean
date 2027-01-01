import JPreservationLocalInst

/-!
Complete and invert both branches of a single call to HasBinding,
including the continuation at the state supplied by a fresh declaration.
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

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

theorem Hoisted.resume (h : Hoisted cfg next cx l xs free strict post)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_var_decls_2"
      [l,ls xs,flag free,flag strict,normalOut next.val emptyRV]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_var_decls_2 step code (quiet_normal rfl h.state .empty) with
  | red_spec_binding_inst_var_decls_2 env _ current _ rest conf mode _ child =>
    obtain ⟨ptr,items,c,m,completed⟩ := Catch.quint (unwrap r539 code).2
    rw [show current = next from Subtype.ext (Catch.void_input completed)] at child
    apply h.proof.force child
    change op {} _ [env.val,rest.val,conf.val,mode.val] = _
    rw [ptr,items,c,m]
    exact node_eq r537 (Catch.four_ok (h.state.env_clean h.live) h.keys.clean
      (Branch.boolean_clean _) (Branch.boolean_clean _))

theorem Prepare.selected (act : Prepare cfg st cx l k free strict bit next)
    (h : Hoisted cfg next cx l xs free strict post)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_var_decls_1"
      [l,k,ls xs,flag free,flag strict,normalOut st.val (flag bit)]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_var_decls_1 step code
      (quiet_normal rfl act.place.state (.value (.primitive (.boolean bit)))) with
  | red_spec_binding_inst_var_decls_1_true env _ current _ _ names conf mode _ tail =>
    obtain ⟨ptr,_,items,c,m,seen⟩ := six (unwrap r538 code).2
    obtain ⟨same,yes⟩ := tested_bit (a := F.true_0) (post := current)
      (w := true) (compute_eq (xs := []) r996 rfl rfl) seen
    rw [same.trans (act.preserve yes.symm)] at tail
    apply h.proof.force tail
    change op {} _ [env.val,names.val,conf.val,mode.val] = _
    rw [ptr,items,c,m]
    exact node_eq r537 (Catch.four_ok act.place.live_key h.keys.clean
      (Branch.boolean_clean _) (Branch.boolean_clean _))
  | red_spec_binding_inst_var_decls_1_false intermediate env _ current _ name names conf mode _
      create tail =>
    obtain ⟨ptr,key,items,c,m,seen⟩ := six (unwrap r538 code).2
    obtain ⟨same,no⟩ := tested_bit (a := F.false_0) (post := current)
      (w := false) false_bit seen
    rw [same] at create tail
    have complete : intermediate.val = normalOut next.val emptyRV := by
      apply (act.create no.symm).force create
      rw [seed_eq (env := env) (k := name) (by rw [key]; exact act.place.name)
        (by rw [ptr]; exact act.place.live_key) c m,ptr,key]
    apply h.resume tail
    change op {} _ [env.val,names.val,conf.val,mode.val,intermediate.val] = _
    rw [ptr,items,c,m,complete]
    exact node_eq r539 (Catch.five_ok act.place.live_key h.keys.clean
      (Branch.boolean_clean _) (Branch.boolean_clean _)
      (Outcome.clean (.terminated h.state (.normal .empty))))

theorem Prepare.force (act : Prepare cfg st cx l k free strict bit next)
    (h : Hoisted cfg next cx l xs free strict post)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = varRequest l (k :: xs) free strict) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_var_decls step code (quiet rfl) with
  | red_spec_binding_inst_var_decls_nil =>
    have empty := (Catch.quad (unwrap r537 code).2).2.1
    rw [nil_eq] at empty
    cases empty
  | red_spec_binding_inst_var_decls_cons pending env _ _ name names conf mode _ probe tail =>
    obtain ⟨ptr,list,c,m⟩ := Catch.quad (unwrap r537 code).2
    obtain ⟨key,items,clean⟩ := cons_view (a := name.val) (tail := names.val) list
      (q := k) (xs := xs) rfl
    obtain ⟨_,form⟩ := (Stored.typed names.property).1 rfl clean
    have shape : names.val = ls xs := by rw [← items,form]; rfl
    have seen : pending.val = normalOut st.val (flag bit) := by
      apply Response.force act.checked probe
      change op {} _ [env.val,name.val] = _
      rw [ptr,key]
      exact node_eq r706 (both_ok act.place.live_key act.place.name.clean)
    apply act.selected h tail
    change op {} _ [env.val,name.val,names.val,conf.val,mode.val,pending.val] = _
    rw [ptr,key,shape,c,m,seen]
    have flagOk := normal_ok act.place.state (.primitive (.boolean bit))
    apply node_eq r538
    simp [act.place.live_key,act.place.name.clean,h.keys.clean,Branch.boolean_clean,flagOk]

end JsProof.JSCert.Typed.Invariant.Local
