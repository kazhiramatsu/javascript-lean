import JSourceDefaultCallReturn

/-!
On return the fallback that propagates an abrupt completion is enabled
only for a context which fails to intercept the completion. Discharge
that test with the actual return record before selecting the last rule.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}

theorem intercepted (state : StateOK after.val) (value : Invariant.Value after.val (.val v))
    (code : e.val = .node "spec_call_default_3" [done after.val (result "return" (.val v))]) :
    holds (F.abort_intercepted_expr_1 e) := by
  change op {} _ [e.val] = yes
  rw [code]
  have ok : (T.node "spec_call_default_3" [done after.val (result "return" (.val v))]).ok = true := by
    rw [T.ok]
    exact single_ok (Outcome.clean (.terminated state (.returned value)))
  exact compute_eq r75 (single_ok ok) rfl

theorem Exit.select (h : Exit after.val r w) (state : StateOK after.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_default_3" [done after.val r]) :
    Local.Step cfg .spec_call_default_3 (.expr st cx e out) := by
  cases h with
  | normal valid => exact at_spec_call_default_3 run code (quiet_normal rfl state valid)
  | @returned v valid =>
    have restricted : ¬ Typed.Routing.Uncaught (.expr st cx e out) :=
      fun no => no (intercepted state valid code)
    cases run with
    | @infer _ xs rule children =>
      obtain ⟨i,mem,act⟩ := Typed.Routing.execution_intercepted_cases rule
        (by change e.val.tag ≠ ""; rw [code]; exact (by decide : ("spec_call_default_3" : String) ≠ "")) restricted
      change i ∈ Typed.Routing.candidates e.val.tag at mem
      have options : Typed.Routing.candidates "spec_call_default_3" = [23] := by decide +kernel
      rw [code,show (T.node "spec_call_default_3"
        [done after.val (result "return" (.val v))]).tag = "spec_call_default_3" from rfl,options] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact family23 act children (k := "spec_call_default_3") code

theorem Exit.force (h : Exit after.val r w) (state : StateOK after.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_default_3" [done after.val r]) :
    out.val = normalOut after.val w := by
  cases h.select state run code with
  | red_spec_call_default_3_return _ t _ rv =>
    exact h.on_return (st := t) (rv := rv) state (singleton (unwrap r591 code).2)
  | red_spec_call_default_3_normal _ t _ rv =>
    exact h.on_normal (st := t) (rv := rv) state (singleton (unwrap r591 code).2)

theorem Exit.iff (h : Exit after.val r w) (state : StateOK after.val)
    (receipt : seen.val = done after.val r) :
    Execution.Derives cfg (.expr st cx (F.spec_call_default_3_1 seen) out) ↔
      out.val = normalOut after.val w := by
  refine ⟨fun run => h.force state run ?_,?_⟩
  · change op {} _ [seen.val] = _
    rw [receipt]
    exact node_eq r591 (single_ok (Outcome.clean (.terminated state h.before)))
  · intro eq
    obtain ⟨answer,run,post⟩ := h.produced state receipt cfg st cx
    exact (Subtype.ext (post.trans eq.symm) : answer = out) ▸ run

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.intercepted
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.select
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.force
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.iff
