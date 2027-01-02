import JSourceBindingFunctions

/-! The function branch consults the actual [[FormalParameters]] slot.
Every run selects the frame in VariableEnvironment before it reads that
slot.  No assumption is made on the form of the candidate result. -/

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

def invoke (fn : E .t_object_loc) (code : E .t_prog) (args : E (.seq .t_value)) :=
  F.spec_binding_inst_4 F.codetype_func_0 (F.Some_1 fn) code args

def entry (ptr p : T) (vs : List Flow.Val) :=
  T.node "spec_binding_inst" [ct,present ptr,p,Formal.argv vs]

theorem Phases.invoke_eq (a : Phases cfg st cx fn.val code.val l vs mid ready)
    (values : args.val = Formal.argv vs) :
    (invoke fn code args).val = entry fn.val code.val vs := by
  change op {} _ [F.codetype_func_0.val,op {} "Some" [fn.val],code.val,args.val] = _
  rw [function_ct,values,show op {} "Some" [fn.val] = present fn.val from
    node_eq r70 (single_ok a.valid)]
  exact node_eq r512 (Catch.four_ok ct_ok (present_ok a.valid)
    a.declarations.clean a.actual.list.2)

theorem Phases.formals (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr st cx e out))
    (tree : e.val = .node "spec_binding_inst_1" [ct,present ptr,p,Formal.argv vs,l]) :
    out.val = normalOut ready.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_1 run tree (quiet rfl) with
  | red_spec_binding_inst_1_not_function _ _ _ kind _ _ _ forbidden _ =>
    have eq : kind.val = ct := (Catch.quint (unwrap r513 tree).2).1
    exact False.elim (forbidden (Subtype.ext (eq.trans function_ct.symm)))
  | red_spec_binding_inst_1_function prior params _ _ fn src actuals env _ method assign child =>
    obtain ⟨kindEq,someEq,srcEq,supplied,envEq⟩ := Catch.quint (unwrap r513 tree).2
    have fnEq : fn.val = ptr := present_view someEq
    have declared : params.val = names := by
      apply (read_formals a.initial (fn := fn) (fnEq.symm ▸ a.valid) ?_).mp method
      rw [fnEq,a.lookup]
    have done : prior.val = normalOut mid.val emptyRV := by
      apply Response.force a.assigned assign
      change op {} _ [actuals.val,env.val,params.val,op {} "prog_intro_strictness" [src.val]] = _
      rw [supplied,envEq,declared,srcEq,a.declarations.strictness]
      exact node_eq r524 (Catch.four_ok a.actual.list.2 a.live names_ok yes_clean)
    apply a.afterFormals child
    change op {} _ [F.codetype_func_0.val,fn.val,src.val,params.val,actuals.val,env.val,prior.val] = _
    rw [kindEq,fnEq,srcEq,declared,supplied,envEq,done]
    apply node_eq r514
    simp [ct_ok,a.valid,a.declarations.clean,names_ok,a.actual.list.2,a.live]
    exact Outcome.clean (.terminated a.second (.normal .empty))

theorem Phases.force (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr st cx e out)) (tree : e.val = entry ptr p vs) :
    out.val = normalOut ready.val emptyRV := by
  cases Script.Global.at_spec_binding_inst run tree (quiet rfl) with
  | red_spec_binding_inst env rest _ _ kind fn src actuals _ split child =>
    obtain ⟨kindEq,fnEq,srcEq,supplied⟩ := Catch.quad (unwrap r512 tree).2
    apply a.formals child
    change op {} _ [kind.val,fn.val,src.val,actuals.val,env.val] = _
    rw [kindEq,fnEq,srcEq,supplied,a.selected split]
    exact node_eq r513 (Catch.five_ok ct_ok (present_ok a.valid) a.declarations.clean
      a.actual.list.2 a.live)

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Phases.invoke_eq
#print axioms JsProof.JSCert.Source.Binding.Phases.formals
#print axioms JsProof.JSCert.Source.Binding.Phases.force
