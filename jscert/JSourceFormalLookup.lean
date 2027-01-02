import JSourceFormalSetup

/-! Invert the actual HasBinding result before choosing between creation and reuse. -/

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

theorem Formal.true_bit : F.true_0.val = Concrete.flag true := compute_eq (xs:=[]) r996 rfl rfl

theorem Formal.Setup.choose (h : Formal.Setup cfg st cx l k x strict bit mid post)
    (noNames : xs.args = []) (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_formal_params_1"
      [rest,l,k,xs,Concrete.flag strict,x,normalOut st.val (Concrete.flag bit)]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_formal_params_1 run code
      (quiet_normal rfl h.place.state (.value (.primitive (.boolean bit)))) with
  | red_spec_binding_inst_formal_params_1_declared _ test _ ys ptr nm names mode arg _ tail =>
    obtain ⟨_,locEq,keyEq,keysEq,strictEq,valueEq,held⟩ := seven (unwrap r525 code).2
    obtain ⟨same,hit⟩ := tested_bit (post:=test) (a:=F.true_0) Formal.true_bit held
    rw [same,← h.present hit.symm] at tail
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    apply h.set.force noNames tail (rest:=ys.val)
    change op {} _ [ys.val,ptr.val,nm.val,names.val,mode.val,arg.val] = _
    rw [locEq,keyEq,keysEq,strictEq,valueEq]
    exact node_eq r527 (Switch.Defaults.six ok.1 h.place.live_key h.place.name.clean
      (keysEq ▸ ok.2.2.2.1) (Branch.boolean_clean _) h.value.clean)
  | red_spec_binding_inst_formal_params_1_not_declared _ test _ ys ptr nm names mode arg _ answer make tail =>
    obtain ⟨_,locEq,keyEq,keysEq,strictEq,valueEq,held⟩ := seven (unwrap r525 code).2
    obtain ⟨same,miss⟩ := tested_bit (post:=test) (a:=F.false_0) (w:=false) false_bit held
    rw [same] at make tail
    have written := (h.create miss.symm).force make (by
      change op {} _ [ptr.val,nm.val,(F.None_0 (a:=.t_bool)).val] = _
      rw [locEq,keyEq,Formal.none]
      exact node_eq r695 (three_ok h.place.live_key h.place.name.clean
        (Typed.Invariant.Source.clean (.none (a:=.t_bool)))))
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    apply h.resume noNames tail (rest:=ys.val)
    change op {} _ [ys.val,ptr.val,nm.val,names.val,mode.val,arg.val,answer.val] = _
    rw [locEq,keyEq,keysEq,strictEq,valueEq,written]
    exact node_eq r526 (Switch.Defaults.seven ok.1 h.place.live_key h.place.name.clean
      (keysEq ▸ ok.2.2.2.1) (Branch.boolean_clean _) h.value.clean
      (Outcome.clean (.terminated h.set.place.state (.normal .empty))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.true_bit
#print axioms JsProof.JSCert.Source.Formal.Setup.choose
