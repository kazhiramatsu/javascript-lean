import JSourceFormalCreate
import JPreservationLocalSearch

/-! The formal list controls termination. Extra actual arguments do not trigger additional bindings. -/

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

theorem Formal.empty (state : StateOK st.val) (noNames : xs.args = [])
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_formal_params"
      [rest,l,xs,Concrete.flag strict]) :
    out.val = normalOut st.val emptyRV := by
  cases at_spec_binding_inst_formal_params run code (quiet rfl) with
  | red_spec_binding_inst_formal_params_empty => exact Catch.void_eq state
  | red_spec_binding_inst_formal_params_non_empty _ _ _ _ _ _ name tail =>
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have list : (F.sym47 name tail).val = ls (name.val :: tail.val.args) :=
      compute_eq r47 (inputs ok.2.2.1) rfl
    have cons := (Catch.quad (unwrap r524 code).2).2.2.1
    rw [← cons,list] at noNames
    cases noNames

theorem Formal.end_write (state : StateOK post.val) (noNames : xs.args = [])
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_formal_params_4"
      [rest,l,xs,Concrete.flag strict,normalOut post.val emptyRV]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_formal_params_4 run code (quiet_normal rfl state .empty) with
  | red_spec_binding_inst_formal_params_4 _ finish _ ys ptr names mode _ more =>
    obtain ⟨argsEq,locEq,keysEq,strictEq,void⟩ := Catch.quint (unwrap r528 code).2
    have same : finish = post := Subtype.ext (Catch.void_input void)
    rw [same] at more
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have image : (F.spec_binding_inst_formal_params_4 ys ptr names mode).val =
        .node "spec_binding_inst_formal_params" [ys.val,ptr.val,names.val,mode.val] :=
      node_eq r524 (Catch.four_ok ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1)
    rw [argsEq,locEq,keysEq,strictEq] at image
    exact Formal.empty state noNames more image

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.empty
#print axioms JsProof.JSCert.Source.Formal.end_write
