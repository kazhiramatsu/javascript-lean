import JPreservationGlobalProbe

/-! Global declaration instantiation without functions or var declarations.
    First derive the result of every possible run. Then exhibit a run to
    give the converse without assuming that evaluation terminates. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}

variable {program : Prog}

theorem not_a_call (scope : Scope st.val) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst_1" [globalCode,absent,p,nilV,globalEnv]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_1 run code (quiet rfl) with
  | red_spec_binding_inst_1_function =>
    exact False.elim (not_function (Catch.quint (unwrap r513 code).2).1)
  | red_spec_binding_inst_1_not_function env _ _ ct src actuals _ _ next =>
    obtain ⟨ctEq,_,pEq,supplied,envEq⟩ := Catch.quint (unwrap r513 code).2
    apply setup_functions scope plain next
    change op {} "spec_binding_inst_3" [ct.val,(@F.None_0 .t_object_loc).val,
      src.val,(@F.nil_0 .t_string).val,actuals.val,env.val] = _
    rw [ctEq,Catch.none_eq,pEq,nil_eq,supplied,envEq]
    apply node_eq r515
    simp [global_clean,Catch.none_ok,plain.clean,Catch.nil_ok,globalEnv_clean]

theorem binding_result (scope : Scope st.val) (root : Root cx) (plain : Plain p)
    (run : Execution.Derives cfg (.expr st cx e o))
    (code : e.val = .node "spec_binding_inst" [globalCode,absent,p,nilV]) :
    o.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst run code (quiet rfl) with
  | red_spec_binding_inst env rest _ _ ct fn src actuals _ split next =>
    obtain ⟨ctEq,fnEq,pEq,supplied⟩ := Catch.quad (unwrap r512 code).2
    have envEq : env.val = globalEnv :=
      cons_root (a := env.val) (b := rest.val) ((congrArg Subtype.val split.symm).trans root)
    apply not_a_call scope plain next
    change op {} "spec_binding_inst_1" [ct.val,fn.val,src.val,actuals.val,env.val] = _
    rw [ctEq,fnEq,pEq,supplied,envEq]
    exact node_eq r513 (Catch.five_ok global_clean Catch.none_ok plain.clean Catch.nil_ok globalEnv_clean)

theorem invocation (plain : Plain program.val) :
    (invoke program).val = .node "spec_binding_inst" [globalCode,absent,program.val,nilV] := by
  change op {} "spec_binding_inst" [F.codetype_global_0.val,(@F.None_0 .t_object_loc).val,
    program.val,(@F.nil_0 .t_value).val] = _
  rw [global_ct,Catch.none_eq,nil_eq]
  exact node_eq r512 (Catch.four_ok global_clean Catch.none_ok plain.clean Catch.nil_ok)

theorem binding_exists (cfg : Input) (scope : Scope st.val) (root : Root cx)
    (plain : Plain program.val) :
    Execution.Derives cfg (.expr st cx (invoke program) (F.out_void_1 st)) := by
  have functions : F.nil_0 = F.prog_funcdecl_1 program :=
    Subtype.ext (nil_eq.trans plain.functions.symm)
  have variables : F.prog_vardecl_1 program = F.nil_0 :=
    Subtype.ext (plain.variables.trans nil_eq.symm)
  have args := identifier_exists cfg cx scope.state scope.chain scope.dispatch spelling
  refine .red_spec_binding_inst globalLoc F.nil_0 st cx F.codetype_global_0 F.None_0
    program F.nil_0 _ (variable_head root) ?_
  refine .red_spec_binding_inst_1_not_function globalLoc st cx F.codetype_global_0
    program F.nil_0 _ differ ?_
  refine .red_spec_binding_inst_3 F.false_0 globalLoc st cx F.codetype_global_0 F.None_0
    program F.nil_0 F.nil_0 F.nil_0 (F.out_void_1 st) _ ?_ functions
    (.red_spec_binding_inst_function_decls_nil _ _ _ _ _) ?_
  · unfold choose
    rw [ite_eq_right not_eval]
  refine .red_spec_binding_inst_4 F.false_0 globalLoc st st cx F.codetype_global_0 F.None_0
    program F.nil_0 F.nil_0 _ ?_
  refine .red_spec_binding_inst_5 (notFound st) globalLoc st cx F.codetype_global_0 F.None_0
    program F.nil_0 F.nil_0 F.false_0 _ args ?_
  refine .red_spec_binding_inst_6_no_arguments globalLoc st st cx F.codetype_global_0 F.None_0
    program F.nil_0 F.nil_0 F.false_0 F.false_0 _ (fun h => differ h.1) ?_
  refine .red_spec_binding_inst_8 st globalLoc cx program F.false_0 _ ?_
  rw [variables]
  exact .red_spec_binding_inst_var_decls_nil _ _ _ _ _

theorem binding_iff (cfg : Input) (scope : Scope st.val) (root : Root cx)
    (plain : Plain program.val) :
    Execution.Derives cfg (.expr st cx (invoke program) o) ↔ o = F.out_void_1 st := by
  constructor
  · intro run
    exact Subtype.ext ((binding_result scope root plain run (invocation plain)).trans
      (void_result scope.state).symm)
  · rintro rfl
    exact binding_exists cfg scope root plain

end JsProof.JSCert.Typed.Invariant.Script.Global
