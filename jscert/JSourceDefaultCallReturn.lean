import JSourceBindingRun

/-!
A function call intercepts a return, preserving its value and post-state.
A normal completion discards its last statement value. Both cases include
all derivations of the execution judgment in JsPrettyRules 3146–3172.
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

inductive Exit (s : T) : T → T → Prop where
  | returned {v : Flow.Val} (value : Invariant.Value s (.val v)) :
      Exit s (result "return" (.val v)) (.val v)
  | normal {x : T} (valid : Normal s x) : Exit s (result "normal" x) Concrete.undef

theorem Exit.before (h : Exit s r w) : Invariant.Result s r := by
  cases h with
  | returned valid => exact .returned valid
  | normal valid => exact .normal valid

theorem Exit.value (h : Exit s r w) : Invariant.Value s w := by
  cases h with
  | returned valid => exact valid
  | normal => exact .primitive .undef

theorem undefined_out (state : StateOK after.val) :
    (F.out_ter_2 after (F.value_prim_1 F.undef_0)).val = normalOut after.val Concrete.undef := by
  change op {} "out_ter" [after.val,op {} "res_normal"
    [op {} "resvalue_value" [(F.value_prim_1 F.undef_0).val]]] = _
  rw [Catch.undefined_value]
  exact emit_value state (.primitive .undef)

theorem Exit.on_return {rv : E .t_resvalue} (h : Exit after.val r w)
    (state : StateOK after.val)
    (receipt : (F.out_ter_2 st (F.res_return_1 rv)).val = done after.val r) :
    (F.out_ter_2 st rv).val = normalOut after.val w := by
  obtain ⟨same,actual,ok⟩ := unroll_done receipt
  have raw : op {} "res_return" [rv.val] = result "return" rv.val :=
    compute_eq r474 (single_ok (single_arg ok)) rfl
  change Concrete.normal (op {} "res_return" [rv.val]) = r at actual
  rw [raw] at actual
  have kind : result "return" rv.val = r := actual
  cases h with
  | @returned v valid =>
    have eq : Concrete.asVal rv.val = T.val v := congrArg (fun t => t.atN 1) kind
    have clean := single_arg ok
    change op {} "out_ter" [st.val,op {} "res_normal" [rv.val]] = _
    rw [same,compute_eq (v := result "normal" rv.val) r472 (single_ok clean) rfl]
    have slots : result "normal" rv.val = result "normal" (.val v) := by
      unfold result
      rw [eq]
      rfl
    rw [slots]
    exact emit state (.normal (.value valid))
  | normal => cases kind

theorem Exit.on_normal {rv : E .t_resvalue} (h : Exit after.val r w)
    (state : StateOK after.val)
    (receipt : (F.out_ter_2 st (F.res_normal_1 rv)).val = done after.val r) :
    (F.out_ter_2 st (F.value_prim_1 F.undef_0)).val = normalOut after.val w := by
  obtain ⟨same,kind⟩ := normal_stored receipt
  have eq : st = after := Subtype.ext same
  subst st
  cases h with
  | returned => cases kind
  | normal => exact undefined_out state

theorem Exit.produced (h : Exit after.val r w) (state : StateOK after.val)
    (receipt : seen.val = done after.val r) (cfg : Input) (st : St) (cx : Ctx) :
    ∃ out, Execution.Derives cfg (.expr st cx (F.spec_call_default_3_1 seen) out) ∧
      out.val = normalOut after.val w := by
  cases h with
  | @returned v valid =>
    let rv : E .t_resvalue := ⟨.val v,(Normal.value valid).typed state⟩
    have actual : (F.out_ter_2 after (F.res_return_1 rv)).val =
        done after.val (result "return" (.val v)) := by
      change op {} "out_ter" [after.val,op {} "res_return" [.val v]] = _
      rw [compute_eq (v := result "return" (.val v)) r474 (single_ok valid.clean) rfl]
      exact emit state (.returned valid)
    rw [show seen = F.out_ter_2 after (F.res_return_1 rv) from Subtype.ext (receipt.trans actual.symm)]
    exact ⟨_,.red_spec_call_default_3_return _ _ _ rv,emit_normal state (.value valid)⟩
  | @normal x valid =>
    let rv : E .t_resvalue := ⟨x,valid.typed state⟩
    have actual : (F.out_ter_2 after (F.res_normal_1 rv)).val = normalOut after.val x :=
      emit_normal state valid
    rw [show seen = F.out_ter_2 after (F.res_normal_1 rv) from Subtype.ext (receipt.trans actual.symm)]
    exact ⟨_,.red_spec_call_default_3_normal _ _ _ rv,undefined_out state⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.Exit.before
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.value
#print axioms JsProof.JSCert.Source.DefaultCall.undefined_out
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.on_return
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.on_normal
#print axioms JsProof.JSCert.Source.DefaultCall.Exit.produced
