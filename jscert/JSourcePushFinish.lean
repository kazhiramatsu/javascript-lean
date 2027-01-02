import JSourcePushWrite
import JSourceDiscardPush

/-! The final length write supplies both the state and the direction of control. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

theorem Push.finish {written : E .t_out} (ok : StateOK post.val)
    (value : x.val.ok = true) (normal : written.val = normalOut post.val emptyRV) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_6_2 x written) out) ↔
      out = F.out_ter_2 post x := by
  constructor
  · intro run
    have code : (F.spec_call_array_proto_push_6_2 x written).val =
        .node "spec_call_array_proto_push_6" [x.val,normalOut post.val emptyRV] := by
      change op {} _ [x.val,written.val] = _
      rw [normal]
      exact node_eq r585 (both_ok value (Outcome.clean (.terminated ok (.normal .empty))))
    generalize F.spec_call_array_proto_push_6_2 x written = e at code run
    cases at_spec_call_array_proto_push_6 run code (quiet_normal rfl ok .empty) with
    | red_spec_call_array_proto_push_6 _ next _ item res _ =>
      obtain ⟨right,seen⟩ := pair_args (unwrap r585 code).2
      rw [show item = x from Subtype.ext right,show next = post from Subtype.ext (unroll_done seen).1]
  · intro eq
    have empty : F.res_empty_0.val = Concrete.result "normal" emptyRV := compute_eq r469 rfl rfl
    have final : written = F.out_ter_2 post F.res_empty_0 := by
      apply Subtype.ext
      change written.val = op {} "out_ter" [post.val,F.res_empty_0.val]
      rw [empty,normal]
      exact (emit ok (.normal .empty)).symm
    rw [final,eq]
    apply Execution.Derives.red_spec_call_array_proto_push_6
    unfold Execution.normalCompletion
    rw [empty]
    rfl

theorem Push.write_abrupt {raised : E .t_out} (jump : Receiver.Jump raised)
    (ptr : l.val.ok = true) (value : x.val.ok = true)
    (put : ∀ ret, Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 l F.lit27 x F.throw_true_0) ret) ↔ ret = raised) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_5_2 l x) out) ↔
      out = raised := by
  rw [Push.write ptr value]
  constructor
  · rintro ⟨ret,run,next⟩
    rw [(put ret).mp run] at next
    exact (Discard.length_written jump value).mp next
  intro eq
  exact ⟨raised,(put _).mpr rfl,(Discard.length_written jump value).mpr eq⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.finish
#print axioms JsProof.JSCert.Source.Push.write_abrupt
