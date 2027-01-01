import JPreservationGlobalDecl

/-! In the function and arguments phases the latest state must be the
    starting state. The rules pass through two independent outcomes. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


theorem guard8 (plain : Plain p) (ok : a.ok = true) :
    [globalCode,absent,p,nilV,nilV,no,globalEnv,a].all T.ok = true := by
  simp [global_clean,Catch.none_ok,plain.clean,Catch.nil_ok,Catch.no_ok,globalEnv_clean,ok]

theorem probe_arguments (scope : Scope st.val) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_5"
      [globalCode,absent,p,nilV,nilV,no,globalEnv]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_5 run code (quiet rfl) with
  | red_spec_binding_inst_5 found env _ _ ct fn program names actuals config _ probe next =>
    obtain ⟨ctEq,fnEq,pEq,declared,supplied,configEq,envEq⟩ := seven (unwrap r517 code).2
    have prior : found.val = normalOut st.val no := by
      apply identifier_missing scope.state scope.chain scope.dispatch probe
      change op {} "spec_env_record_has_binding" [env.val,F.lit19.val] = _
      rw [envEq,spelling]
      exact node_eq r706 (both_ok globalEnv_clean (text_clean _))
    apply after_probe scope.state plain next
    change op {} "spec_binding_inst_6" [ct.val,fn.val,program.val,names.val,actuals.val,
      config.val,env.val,found.val] = _
    rw [ctEq,fnEq,pEq,declared,supplied,configEq,envEq,prior]
    exact node_eq r518 (guard8 plain (normal_ok scope.state (.primitive (.boolean false))))

theorem after_functions (scope : Scope st.val) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_4"
      [globalCode,absent,p,nilV,nilV,no,globalEnv,normalOut st.val emptyRV]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_4 run code (quiet_normal rfl scope.state .empty) with
  | red_spec_binding_inst_4 config env _ after _ ct fn program names actuals _ next =>
    obtain ⟨ctEq,fnEq,pEq,declared,supplied,configEq,envEq,finished⟩ := eight (unwrap r516 code).2
    have same : after = st := Subtype.ext (Catch.void_input finished)
    subst after
    apply probe_arguments scope plain next
    change op {} "spec_binding_inst_5"
      [ct.val,fn.val,program.val,names.val,actuals.val,config.val,env.val] = _
    rw [ctEq,fnEq,pEq,declared,supplied,configEq,envEq]
    apply node_eq r517
    simp [global_clean,Catch.none_ok,plain.clean,Catch.nil_ok,Catch.no_ok,globalEnv_clean]

theorem setup_functions (scope : Scope st.val) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_3" [globalCode,absent,p,nilV,nilV,globalEnv]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_3 run code (quiet rfl) with
  | red_spec_binding_inst_3 config env _ _ ct fn program funcs names actuals prior _ selected decls phase next =>
    obtain ⟨ctEq,fnEq,pEq,declared,supplied,envEq⟩ := six (unwrap r515 code).2
    have configEq : config.val = no := by
      have which : ct = F.codetype_global_0 := Subtype.ext (ctEq.trans global_ct.symm)
      rw [selected,which]
      unfold choose
      rw [ite_eq_right not_eval,false_bit]
    have listEq : funcs.val = nilV := by
      rw [decls]
      change op {} "prog_funcdecl" [program.val] = _
      rw [pEq,plain.functions]
    have finished : prior.val = normalOut st.val emptyRV := by
      apply functions_empty (a := globalEnv) (b := op {} "prog_intro_strictness" [p])
        (c := no) scope.state phase
      change op {} "spec_binding_inst_function_decls"
        [env.val,funcs.val,op {} "prog_intro_strictness" [program.val],config.val] = _
      rw [envEq,listEq,pEq,configEq]
      exact node_eq r529 (Catch.four_ok globalEnv_clean Catch.nil_ok plain.strict Catch.no_ok)
    apply after_functions scope plain next
    change op {} "spec_binding_inst_4"
      [ct.val,fn.val,program.val,names.val,actuals.val,config.val,env.val,prior.val] = _
    rw [ctEq,fnEq,pEq,declared,supplied,configEq,envEq,finished]
    exact node_eq r516 (guard8 plain (Outcome.clean (.terminated scope.state (.normal .empty))))

end JsProof.JSCert.Typed.Invariant.Script.Global
