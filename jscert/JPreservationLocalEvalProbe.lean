import JPreservationLocalEvalPlan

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

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

theorem Plan.found (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_5" [evalCode,absent,p,nilV,nilV,yes,l]) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_5 run code (quiet rfl) with
  | red_spec_binding_inst_5 found env _ _ ct fn src names actuals config _ lookup child =>
    obtain ⟨ctEq,fnEq,pEq,declared,supplied,configEq,envEq⟩ := seven (unwrap r517 code).2
    have prior : found.val = normalOut st.val (flag bit) := by
      apply Response.force a.probe lookup
      change op {} _ [env.val,F.lit19.val] = _
      rw [envEq,spelling]
      exact node_eq r706 (both_ok a.live (text_clean _))
    apply a.skipArguments child
    change op {} _ [ct.val,fn.val,src.val,names.val,actuals.val,
      config.val,env.val,found.val] = _
    rw [ctEq,fnEq,pEq,declared,supplied,configEq,envEq,prior]
    apply node_eq r518
    simp [eval_clean,Catch.none_ok,a.declarations.clean,Catch.nil_ok,yes_clean,a.live,
      normal_ok a.install.state (.primitive (.boolean bit))]

theorem Plan.afterFunctions (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_4"
      [evalCode,absent,p,nilV,nilV,yes,l,normalOut st.val emptyRV]) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_4 run code
      (quiet_normal rfl a.install.state .empty) with
  | red_spec_binding_inst_4 config env _ after _ ct fn src names actuals _ child =>
    obtain ⟨ctEq,fnEq,pEq,declared,supplied,configEq,envEq,finished⟩ := eight (unwrap r516 code).2
    have same : after = st := Subtype.ext (Catch.void_input finished)
    subst after
    apply a.found child
    change op {} _ [ct.val,fn.val,src.val,names.val,actuals.val,config.val,env.val] = _
    rw [ctEq,fnEq,pEq,declared,supplied,configEq,envEq]
    apply node_eq r517
    simp [eval_clean,Catch.none_ok,a.declarations.clean,Catch.nil_ok,yes_clean,a.live]

theorem Plan.functions (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_3" [evalCode,absent,p,nilV,nilV,l]) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_3 run code (quiet rfl) with
  | red_spec_binding_inst_3 config env _ _ ct fn src funcs names actuals prior _ sel decls phase child =>
    obtain ⟨ctEq,fnEq,pEq,declared,supplied,envEq⟩ := six (unwrap r515 code).2
    have configEq : config.val = yes := by
      have ct' : ct = F.codetype_eval_0 := Subtype.ext (ctEq.trans eval_ct.symm)
      rw [sel,ct']
      unfold choose
      rw [ite_eq_left rfl,true_bit]
    have listEq : funcs.val = nilV := by
      rw [decls]
      change op {} "prog_funcdecl" [src.val] = _
      rw [pEq,a.declarations.functions]
    have finished : prior.val = normalOut st.val emptyRV := by
      apply functions_empty (a := l) (b := flag strict) (c := yes) a.install.state phase
      change op {} _ [env.val,funcs.val,op {} "prog_intro_strictness" [src.val],config.val] = _
      rw [envEq,listEq,pEq,configEq,a.declarations.strictness]
      exact node_eq r529 (Catch.four_ok a.live Catch.nil_ok (Branch.boolean_clean _) yes_clean)
    apply a.afterFunctions child
    change op {} _ [ct.val,fn.val,src.val,names.val,actuals.val,config.val,env.val,prior.val] = _
    rw [ctEq,fnEq,pEq,declared,supplied,configEq,envEq,finished]
    apply node_eq r516
    simp [eval_clean,Catch.none_ok,a.declarations.clean,Catch.nil_ok,yes_clean,a.live]
    exact Outcome.clean (.terminated a.install.state (.normal .empty))

end JsProof.JSCert.Typed.Invariant.Local
