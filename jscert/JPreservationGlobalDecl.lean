import JPreservationGlobalSetup

/-! Inversion of the empty declaration lists and the final variable step. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


theorem functions_empty (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_function_decls" [a,nilV,b,c]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_function_decls run code (quiet rfl) with
  | red_spec_binding_inst_function_decls_nil => exact void_result state
  | red_spec_binding_inst_function_decls_cons =>
    exact False.elim (cons_nonempty (Catch.quad (unwrap r529 code).2).2.1)

theorem variables_empty (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_var_decls" [a,nilV,b,c]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_var_decls run code (quiet rfl) with
  | red_spec_binding_inst_var_decls_nil => exact void_result state
  | red_spec_binding_inst_var_decls_cons =>
    exact False.elim (cons_nonempty (Catch.quad (unwrap r537 code).2).2.1)

theorem variables (state : StateOK st.val) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_8" [p,no,globalEnv]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_8 run code (quiet rfl) with
  | red_spec_binding_inst_8 _ env _ program config _ next =>
    obtain ⟨pEq,configEq,envEq⟩ := triple (unwrap r520 code).2
    apply variables_empty (a := globalEnv) (b := no)
      (c := op {} "prog_intro_strictness" [p]) state next
    change op {} "spec_binding_inst_var_decls" [env.val,op {} "prog_vardecl" [program.val],
      config.val,op {} "prog_intro_strictness" [program.val]] = _
    rw [envEq,pEq,configEq,plain.variables]
    exact node_eq r537 (Catch.four_ok globalEnv_clean Catch.nil_ok Catch.no_ok plain.strict)

theorem after_probe (state : StateOK st.val) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_6"
      [globalCode,absent,p,nilV,nilV,no,globalEnv,normalOut st.val no]) :
    o.val = normalOut st.val emptyRV := by
  have value : Normal st.val no := .value (.primitive (.boolean false))
  cases at_spec_binding_inst_6 run code (quiet_normal rfl state value) with
  | red_spec_binding_inst_6_arguments =>
    exact False.elim (not_function (eight (unwrap r518 code).2).1)
  | red_spec_binding_inst_6_no_arguments env _ after _ _ _ program _ _ config bit _ _ next =>
    obtain ⟨_,_,pEq,_,_,configEq,envEq,receipt⟩ := eight (unwrap r518 code).2
    have same : after = st := Subtype.ext (Branch.read_bool (b := false) receipt).1
    subst after
    apply variables state plain next
    change op {} "spec_binding_inst_8" [program.val,config.val,env.val] = _
    rw [pEq,configEq,envEq]
    exact node_eq r520 (three_ok plain.clean Catch.no_ok globalEnv_clean)

end JsProof.JSCert.Typed.Invariant.Script.Global
