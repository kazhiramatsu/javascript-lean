import JSourceBindingFormals

/-! A derivation through all nine binding-instantiation steps, with
the exact state produced by the immutable arguments binding. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc} {code : E .t_prog}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

theorem Phases.run (a : Phases cfg st cx fn.val code.val l vs mid ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st cx (invoke fn code args) (F.out_void_1 ready)) := by
  obtain ⟨env,tail,pick,envEq,_⟩ := a.head
  have functions : F.nil_0 = F.prog_funcdecl_1 code :=
    Subtype.ext (nil_eq.trans a.declarations.functions.symm)
  have variables : F.prog_vardecl_1 code = F.nil_0 :=
    Subtype.ext (a.declarations.variables.trans nil_eq.symm)
  have bind : Execution.Derives cfg (.expr st cx
      (F.spec_binding_inst_formal_params_4 args env ArgObject.formal
        (F.prog_intro_strictness_1 code)) (F.out_void_1 mid)) := by
    apply (Response.iff a.assigned ?_).mpr (Catch.void_eq a.second)
    change op {} _ [args.val,env.val,ArgObject.formal.val,
      op {} "prog_intro_strictness" [code.val]] = _
    rw [values,envEq,ArgObject.formal_eq,a.declarations.strictness]
    exact node_eq r524 (Catch.four_ok a.actual.list.2 a.live names_ok yes_clean)
  have lookup : Execution.Derives cfg (.expr mid cx
      (F.spec_env_record_has_binding_2 env F.lit19) (F.out_ter_2 mid F.false_0)) := by
    apply (Response.iff a.probe ?_).mpr (bit_out (b := false) a.second false_bit)
    change op {} _ [env.val,F.lit19.val] = _
    rw [envEq,spelling]
    exact node_eq r706 (both_ok a.live (text_clean _))
  have install : Execution.Derives cfg (.expr mid cx
      (F.spec_binding_inst_arg_obj_5 fn ArgObject.formal args env (F.prog_intro_strictness_1 code))
      (F.out_void_1 ready)) := by
    apply (a.installed.iff ?_).mpr (Catch.void_eq a.final)
    change op {} _ [fn.val,ArgObject.formal.val,args.val,env.val,
      op {} "prog_intro_strictness" [code.val]] = _
    rw [values,envEq,ArgObject.formal_eq,a.declarations.strictness]
    exact node_eq r521 (Catch.five_ok a.valid names_ok a.actual.list.2 a.live yes_clean)
  refine .red_spec_binding_inst env tail st cx F.codetype_func_0 (F.Some_1 fn)
    code args _ pick ?_
  refine .red_spec_binding_inst_1_function (F.out_void_1 mid) ArgObject.formal st cx fn
    code args env _ ((read_formals a.initial a.valid a.lookup).mpr ArgObject.formal_eq) bind ?_
  refine .red_spec_binding_inst_2 st ArgObject.formal mid cx fn code args env _ ?_
  refine .red_spec_binding_inst_3 F.false_0 env mid cx F.codetype_func_0 (F.Some_1 fn)
    code F.nil_0 ArgObject.formal args (F.out_void_1 mid) _ ?_ functions
    (.red_spec_binding_inst_function_decls_nil _ _ _ _ _) ?_
  · unfold choose
    rw [ite_eq_right (Ne.symm differ)]
  refine .red_spec_binding_inst_4 F.false_0 env mid mid cx F.codetype_func_0 (F.Some_1 fn)
    code ArgObject.formal args _ ?_
  refine .red_spec_binding_inst_5 (F.out_ter_2 mid F.false_0) env mid cx F.codetype_func_0
    (F.Some_1 fn) code ArgObject.formal args F.false_0 _ lookup ?_
  refine .red_spec_binding_inst_6_arguments (F.out_void_1 ready) env mid mid cx fn code
    ArgObject.formal args F.false_0 _ install ?_
  refine .red_spec_binding_inst_7 mid ready cx code F.false_0 env _ ?_
  refine .red_spec_binding_inst_8 ready env cx code F.false_0 _ ?_
  rw [variables]
  exact .red_spec_binding_inst_var_decls_nil _ _ _ _ _

theorem Phases.response (a : Phases cfg st cx fn.val code.val l vs mid ready) :
    Response cfg st cx (entry fn.val code.val vs) (normalOut ready.val emptyRV) :=
  ⟨⟨_,_,a.invoke_eq (args := a.actual.terms) rfl,Catch.void_eq a.final,a.run rfl⟩,
    fun child tree => a.force child tree⟩

theorem Phases.exact (a : Phases cfg st cx fn.val code.val l vs mid ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st cx (invoke fn code args) out) ↔
      out = F.out_void_1 ready := by
  refine ⟨fun run => Subtype.ext ?_,?_⟩
  · exact (a.force run (a.invoke_eq values)).trans (Catch.void_eq a.final).symm
  · rintro rfl
    exact a.run values

theorem Phases.unique {later next : St}
    (a : Phases cfg st cx fn.val code.val l vs mid ready)
    (b : Phases cfg st cx fn.val code.val l vs later next) : next = ready := by
  have run := b.run (args := a.actual.terms) rfl
  exact Subtype.ext (Catch.void_input (a.force run (a.invoke_eq rfl)))

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Phases.run
#print axioms JsProof.JSCert.Source.Binding.Phases.response
#print axioms JsProof.JSCert.Source.Binding.Phases.exact
#print axioms JsProof.JSCert.Source.Binding.Phases.unique
