import JSourceRefThrow

/-! Keep the exact two premises of the reference PutValue and simple
    assignment steps. The configurable relation is used only for the
    child [[Put]], leaving the completion logic to Execution. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

inductive ObjectRef.Assign (put : Judgment → Prop) (cfg : Input) : Judgment → Prop where
  | step {entry st : E .t_state} {cx : E .t_execution_ctx} {a : E .t_resvalue} {v : E .t_value} {written out : E .t_out}
      (update : ObjectRef.Via put (.expr st cx (F.spec_put_value_2 a v) written))
      (exit : Execution.Derives cfg (.expr st cx (F.expr_assign_5_2 v written) out)) :
      Assign put cfg (.expr entry cx (F.expr_assign_4_2 a (F.ret_2 st v)) out)

variable {put : Judgment → Prop}

theorem ObjectRef.assign (state : StateOK st.val) (target : a.val.ok = true)
    (value : v.val.ok = true) :
    ObjectRef.Assign put cfg (.expr entry cx (F.expr_assign_4_2 a (F.ret_2 st v)) out) ↔
      ∃ written, ObjectRef.Via put (.expr st cx (F.spec_put_value_2 a v) written) ∧
        Execution.Derives cfg (.expr st cx (F.expr_assign_5_2 v written) out) := by
  refine ⟨fun run => ?_,by rintro ⟨_,store,tail⟩; exact .step store tail⟩
  have code := ObjectRef.after_rhs state target value
  generalize F.expr_assign_4_2 a (F.ret_2 st v) = e at code run
  cases run with
  | @step _ current _ x item written _ store tail =>
    obtain ⟨chosen,reply⟩ := pair_args (unwrap r220 code).2
    obtain ⟨when_,rhs⟩ := read_answer reply
    rw [show item = v from Subtype.ext rhs,show current = st from Subtype.ext when_] at store tail
    rw [show x = a from ObjectRef.same_slot target chosen] at store
    exact ⟨written,store,tail⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ObjectRef.assign
