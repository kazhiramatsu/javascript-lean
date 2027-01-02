import JSourceDiscardFor
import JSourceSetterJump
import JSourceReceiverApply
import JTIntro

/-! At a zero-length push continuation carrying a newly allocated TypeError the original typed rules derive two distinct answers. The repaired relation has exactly one. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.DiscardSteps
variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out raised : E .t_out} {expr : E .t_ext_expr}
  {l : E .t_object_loc} {x y : E .t_value} {tail : E (.seq .t_value)}
  {idx : E .t_int}

theorem Discard.reference {r : E .t_res} (h : Receiver.Jump (F.out_ter_2 post r))
    (hx : x.val.ok = true) :
    let thrown := F.out_ter_2 post r
    let term := F.spec_call_array_proto_push_6_2 x thrown
    Typed.Derives cfg (.expr st cx term thrown) ∧
    Typed.Derives cfg (.expr st cx term (F.out_ter_2 post x)) ∧
    F.out_ter_2 post x ≠ thrown ∧
    (Execution.Derives cfg (.expr st cx term out) ↔ out = thrown) := by
  intro thrown term
  have code : term.val = .node "spec_call_array_proto_push_6" [x.val,thrown.val] :=
    node_eq r585 (both_ok hx h.clean)
  obtain ⟨take,abort,free⟩ := Discard.route (expr := term) h
    (by rw [code]; simp [T.ok,hx,show thrown.val.ok = true from h.clean])
    (by rw [code]; rfl) (by rw [code]; rfl)
  refine ⟨.red_expr_abort _ _ _ _ take abort free,
    .red_spec_call_array_proto_push_6 _ _ _ _ _,?_,Discard.length_written h hx⟩
  intro clash
  exact Setter.no_return (s := post.val) (r := (F.resvalue_value_1 x).val) h
    (congrArg Subtype.val clash)

def Discard.zero : E .t_value := F.value_prim_1 (F.prim_number_1 F.JsNumber_zero_0)

theorem Discard.zero_ok : Discard.zero.val.ok = true :=
  (total_value_prim_1 _ (total_prim_number_1 _ total_JsNumber_zero_0.2).2).2

theorem Discard.type_error (cfg : Input) (cx : E .t_execution_ctx) (out : E .t_out) :
    let ok : StateOK F.state_initial_0.val := by rw [show F.state_initial_0.val = initial by rfl']; exact initial_state
    let at1 : Allocation F.state_initial_0.val 1 := by rw [show F.state_initial_0.val = initial by rfl']; exact allocation_start
    let error := TypeErrorBox.thrown ok at1
    let written := F.out_ter_2 (TypeErrorBox.after ok at1) Discard.zero
    let term := F.spec_call_array_proto_push_6_2 Discard.zero error
    Typed.Derives cfg (.expr F.state_initial_0 cx term error) ∧
    Typed.Derives cfg (.expr F.state_initial_0 cx term written) ∧ written ≠ error ∧
    (Execution.Derives cfg (.expr F.state_initial_0 cx term out) ↔ out = error) := by
  intro ok at1 error written term
  exact Discard.reference (post := TypeErrorBox.after ok at1)
    (r := F.res_throw_1 (TypeErrorBox.pointer ok at1)) (Receiver.type_error ok at1)
    Discard.zero_ok

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Discard.reference
#print axioms JsProof.JSCert.Source.Discard.zero_ok
#print axioms JsProof.JSCert.Source.Discard.type_error
