import JSourceBindingArguments

/-! For functions, declarations are non-configurable. With no declarations,
both declaration lists leave the current state intact. -/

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

theorem Phases.afterFunctions (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr mid cx e out))
    (tree : e.val = .node "spec_binding_inst_4"
      [ct,present ptr,p,names,Formal.argv vs,no,l,normalOut mid.val emptyRV]) :
    out.val = normalOut ready.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_4 run tree (quiet_normal rfl a.second .empty) with
  | red_spec_binding_inst_4 config env _ after _ kind fn src params actuals _ child =>
    obtain ⟨kindEq,fnEq,srcEq,declared,supplied,configEq,envEq,finished⟩ := eight (unwrap r516 tree).2
    have same : after = mid := Subtype.ext (Catch.void_input finished)
    subst after
    apply a.found child
    change op {} _ [kind.val,fn.val,src.val,params.val,actuals.val,config.val,env.val] = _
    rw [kindEq,fnEq,srcEq,declared,supplied,configEq,envEq]
    apply node_eq r517
    simp [ct_ok,present_ok a.valid,a.declarations.clean,names_ok,a.actual.list.2,no_ok,a.live]

theorem Phases.functions (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr mid cx e out))
    (tree : e.val = .node "spec_binding_inst_3" [ct,present ptr,p,names,Formal.argv vs,l]) :
    out.val = normalOut ready.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_3 run tree (quiet rfl) with
  | red_spec_binding_inst_3 config env _ _ kind fn src funcs params actuals prior _ sel decls phase child =>
    obtain ⟨kindEq,fnEq,srcEq,declared,supplied,envEq⟩ := six (unwrap r515 tree).2
    have configEq : config.val = no := by
      have call : kind = F.codetype_func_0 := Subtype.ext (kindEq.trans function_ct.symm)
      rw [sel,call]
      unfold choose
      rw [ite_eq_right (Ne.symm differ),false_bit]
    have listEq : funcs.val = nilV := by
      rw [decls]
      change op {} "prog_funcdecl" [src.val] = _
      rw [srcEq,a.declarations.functions]
    have finished : prior.val = normalOut mid.val emptyRV := by
      apply functions_empty (a := l) (b := yes) (c := no) a.second phase
      change op {} _ [env.val,funcs.val,op {} "prog_intro_strictness" [src.val],config.val] = _
      rw [envEq,listEq,srcEq,configEq,a.declarations.strictness]
      exact node_eq r529 (Catch.four_ok a.live Catch.nil_ok yes_clean no_ok)
    apply a.afterFunctions child
    change op {} _ [kind.val,fn.val,src.val,params.val,actuals.val,config.val,env.val,prior.val] = _
    rw [kindEq,fnEq,srcEq,declared,supplied,configEq,envEq,finished]
    apply node_eq r516
    simp [ct_ok,present_ok a.valid,a.declarations.clean,names_ok,a.actual.list.2,no_ok,a.live]
    exact Outcome.clean (.terminated a.second (.normal .empty))

theorem Phases.afterFormals (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr st cx e out))
    (tree : e.val = .node "spec_binding_inst_2"
      [ct,ptr,p,names,Formal.argv vs,l,normalOut mid.val emptyRV]) :
    out.val = normalOut ready.val emptyRV := by
  cases Local.at_spec_binding_inst_2 run tree (quiet_normal rfl a.second .empty) with
  | red_spec_binding_inst_2 _ params after _ fn src actuals env _ child =>
    obtain ⟨kindEq,fnEq,srcEq,declared,supplied,envEq,finished⟩ := seven (unwrap r514 tree).2
    have same : after = mid := Subtype.ext (Catch.void_input finished)
    subst after
    apply a.functions child
    change op {} _ [F.codetype_func_0.val,op {} "Some" [fn.val],src.val,params.val,actuals.val,env.val] = _
    rw [kindEq,fnEq,srcEq,declared,supplied,envEq,
      show op {} "Some" [ptr] = present ptr from node_eq r70 (single_ok a.valid)]
    apply node_eq r515
    simp [ct_ok,present_ok a.valid,a.declarations.clean,names_ok,a.actual.list.2,a.live]

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Phases.afterFunctions
#print axioms JsProof.JSCert.Source.Binding.Phases.functions
#print axioms JsProof.JSCert.Source.Binding.Phases.afterFormals
