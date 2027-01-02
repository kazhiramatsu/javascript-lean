import JSourceFormalWitness

/-! No alternative argument selection or HasBinding outcome can change the resulting store. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {bit : Bool} {name : T}

theorem Formal.Setup.force (h : Formal.Setup cfg st cx l k x strict bit mid post)
    (selected : Formal.first a = x) (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_formal_params"
      [a,l,ls [k],Concrete.flag strict]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_formal_params run code (quiet rfl) with
  | red_spec_binding_inst_formal_params_empty =>
    have nil := (Catch.quad (unwrap r524 code).2).2.2.1
    rw [nil_eq] at nil
    cases nil
  | red_spec_binding_inst_formal_params_non_empty arg tail _ _ all ptr nm names mode reply _
      supply test next =>
    obtain ⟨argsEq,locEq,packed,strictEq⟩ := Catch.quad (unwrap r524 code).2
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have input := Formal.Supplies.first (args:=all) (arg:=arg) (remaining:=tail) supply ok.1
    rw [argsEq,selected] at input
    obtain ⟨keyEq,noNames,namesOk⟩ := cons_view (q:=k) (xs:=[]) packed rfl
    have result := Response.force h.asked test (by
      change op {} _ [ptr.val,nm.val] = _
      rw [locEq,keyEq]
      exact node_eq r706 (both_ok h.place.live_key h.place.name.clean))
    have tailOK : tail.val.ok = true := by
      rcases supply with ⟨_,_,rfl⟩|same
      · rw [nil_eq]
        exact Catch.nil_ok
      · have clean := ok.1
        rw [same] at clean
        have both := inputs clean
        simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at both
        exact both.2
    apply h.choose noNames next (rest:=tail.val)
    change op {} _ [tail.val,ptr.val,nm.val,names.val,mode.val,arg.val,reply.val] = _
    rw [locEq,keyEq,strictEq,input,result]
    exact node_eq r525 (Switch.Defaults.seven tailOK h.place.live_key h.place.name.clean
      namesOk (Branch.boolean_clean _) h.value.clean
      (normal_ok h.place.state (.primitive (.boolean bit))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.Setup.force
