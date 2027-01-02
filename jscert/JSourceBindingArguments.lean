import JSourceBindingLayout

/-! A negative HasBinding reply forces arguments allocation.  The origin
of the empty completion is the post-allocation state, including the
immutable binding. -/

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

theorem Phases.last (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr ready cx e out))
    (tree : e.val = .node "spec_binding_inst_8" [p,no,l]) :
    out.val = normalOut ready.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_8 run tree (quiet rfl) with
  | red_spec_binding_inst_8 _ env _ src config _ child =>
    obtain ⟨srcEq,configEq,envEq⟩ := triple (unwrap r520 tree).2
    apply variables_empty (a := l) (b := no) (c := yes) a.final child
    change op {} _ [env.val,op {} "prog_vardecl" [src.val],
      config.val,op {} "prog_intro_strictness" [src.val]] = _
    rw [envEq,srcEq,configEq,a.declarations.variables,a.declarations.strictness]
    exact node_eq r537 (Catch.four_ok a.live Catch.nil_ok no_ok yes_clean)

theorem Phases.afterArguments (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr mid cx e out))
    (tree : e.val = .node "spec_binding_inst_7" [p,no,l,normalOut ready.val emptyRV]) :
    out.val = normalOut ready.val emptyRV := by
  cases Local.at_spec_binding_inst_7 run tree (quiet_normal rfl a.final .empty) with
  | red_spec_binding_inst_7 _ after _ src config env _ child =>
    obtain ⟨srcEq,configEq,envEq,finished⟩ := Catch.quad (unwrap r519 tree).2
    have same : after = ready := Subtype.ext (Catch.void_input finished)
    subst after
    apply a.last child
    change op {} _ [src.val,config.val,env.val] = _
    rw [srcEq,configEq,envEq]
    exact node_eq r520 (three_ok a.declarations.clean no_ok a.live)

theorem read_cast {k : String} {v : T} {b : Bool}
    (step : compute {} k [v] = some (Concrete.asVal v))
    (routeOk : route k 1 = some (k,1,"compute"))
    (value : op {} k [v] = flag b) : v = flag b := by
  have ok : (op {} k [v]).ok = true := by rw [value]; exact Branch.boolean_clean _
  exact Branch.read_bool_exact ((compute_eq routeOk (inputs ok) step).symm.trans value)

theorem Phases.create (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr mid cx e out))
    (tree : e.val = .node "spec_binding_inst_6"
      [ct,present ptr,p,names,Formal.argv vs,no,l,normalOut mid.val no]) :
    out.val = normalOut ready.val emptyRV := by
  have result : Normal mid.val no := .value (.primitive (.boolean false))
  cases Script.Global.at_spec_binding_inst_6 run tree (quiet_normal rfl a.second result) with
  | red_spec_binding_inst_6_no_arguments _ _ _ _ kind _ _ _ _ _ bit _ forbidden _ =>
    obtain ⟨kindEq,_,_,_,_,_,_,receipt⟩ := eight (unwrap r518 tree).2
    have bitEq : bit.val = no := read_cast (k := "prim_bool") (b := false) rfl r437
      (read_cast (k := "value_prim") rfl r1016
        (Branch.read_bool_exact (Branch.read_bool (b := false) receipt).2))
    exact False.elim (forbidden ⟨Subtype.ext (kindEq.trans function_ct.symm),
      Subtype.ext (bitEq.trans false_bit.symm)⟩)
  | red_spec_binding_inst_6_arguments created env _ after _ fn src params actuals config _
      allocate child =>
    obtain ⟨_,fnEq,srcEq,declared,supplied,configEq,envEq,receipt⟩ := eight (unwrap r518 tree).2
    have same : after = mid := Subtype.ext (Branch.read_bool (b := false) receipt).1
    subst after
    have installed : created.val = normalOut ready.val emptyRV := by
      apply a.installed.force allocate
      change op {} _ [fn.val,params.val,actuals.val,env.val,
        op {} "prog_intro_strictness" [src.val]] = _
      rw [present_view fnEq,declared,supplied,envEq,srcEq,a.declarations.strictness]
      exact node_eq r521 (Catch.five_ok a.valid names_ok a.actual.list.2 a.live yes_clean)
    apply a.afterArguments child
    change op {} _ [src.val,config.val,env.val,created.val] = _
    rw [srcEq,configEq,envEq,installed]
    exact node_eq r519 (Catch.four_ok a.declarations.clean no_ok a.live
      (Outcome.clean (.terminated a.final (.normal .empty))))

theorem Phases.found (a : Phases cfg st cx ptr p l vs mid ready)
    (run : Execution.Derives cfg (.expr mid cx e out))
    (tree : e.val = .node "spec_binding_inst_5" [ct,present ptr,p,names,Formal.argv vs,no,l]) :
    out.val = normalOut ready.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_5 run tree (quiet rfl) with
  | red_spec_binding_inst_5 found env _ _ kind fn src params actuals config _ lookup child =>
    obtain ⟨kindEq,fnEq,srcEq,declared,supplied,configEq,envEq⟩ := seven (unwrap r517 tree).2
    have prior : found.val = normalOut mid.val no := by
      apply Response.force a.probe lookup
      change op {} _ [env.val,F.lit19.val] = _
      rw [envEq,spelling]
      exact node_eq r706 (both_ok a.live (text_clean _))
    apply a.create child
    change op {} _ [kind.val,fn.val,src.val,params.val,actuals.val,
      config.val,env.val,found.val] = _
    rw [kindEq,fnEq,srcEq,declared,supplied,configEq,envEq,prior]
    apply node_eq r518
    simp [ct_ok,present_ok a.valid,a.declarations.clean,names_ok,a.actual.list.2,no_ok,a.live]
    exact normal_ok a.second (.primitive (.boolean false))

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Phases.last
#print axioms JsProof.JSCert.Source.Binding.Phases.afterArguments
#print axioms JsProof.JSCert.Source.Binding.read_cast
#print axioms JsProof.JSCert.Source.Binding.Phases.create
#print axioms JsProof.JSCert.Source.Binding.Phases.found
