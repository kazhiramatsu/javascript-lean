import JSourceDiscardGuard

/-! Throw or divergence during any push write is the sole outcome of that stage. -/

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

theorem Discard.length_written (h : Receiver.Jump raised) (hx : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_6_2 x raised) out) ↔
      out = raised := by
  let term := F.spec_call_array_proto_push_6_2 x raised
  have code : term.val = .node "spec_call_array_proto_push_6" [x.val,raised.val] :=
    node_eq r585 (both_ok hx h.clean)
  have slot : outAt term.val = Concrete.present raised.val := by rw [code]; rfl
  constructor
  · intro run
    change Execution.Derives cfg (.expr st cx term out) at run
    generalize term = abstractTerm at code slot run
    rcases Discard.invert code (by decide) (by decide +kernel) slot run with ok | step
    · exact ok
    cases step with
    | red_spec_call_array_proto_push_6 _ post _ _ res normal =>
      exact False.elim (Discard.disjoint (post := post) h normal
        ((pair_args (unwrap r585 code).2).2))
  rintro rfl
  obtain ⟨take,abort,free⟩ := Discard.route h
    (by rw [code]; simp [T.ok,hx,h.clean]) slot (by rw [code]; rfl)
  exact .red_expr_abort _ _ _ _ take abort free

theorem Discard.element_written (h : Receiver.Jump raised)
    (hl : l.val.ok = true) (htail : tail.val.ok = true) (hidx : idx.val.ok = true) (hx : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_4_nonempty_3_5 l tail idx x raised) out) ↔
      out = raised := by
  let term := F.spec_call_array_proto_push_4_nonempty_3_5 l tail idx x raised
  have code : term.val = .node "spec_call_array_proto_push_4_nonempty_3" [l.val,tail.val,idx.val,x.val,raised.val] :=
    node_eq r583 (Catch.five_ok hl htail hidx hx h.clean)
  have slot : outAt term.val = Concrete.present raised.val := by rw [code]; rfl
  constructor
  · intro run
    change Execution.Derives cfg (.expr st cx term out) at run
    generalize term = abstractTerm at code slot run
    rcases Discard.invert code (by decide) (by decide +kernel) slot run with ok | step
    · exact ok
    cases step with
    | red_spec_call_array_proto_push_4_nonempty_3 _ post _ _ _ _ _ _ res normal _ =>
      exact False.elim (Discard.disjoint (post := post) h normal
        (singleton (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (unwrap r583 code).2).2).2).2).2))
  rintro rfl
  obtain ⟨take,abort,free⟩ := Discard.route h
    (by rw [code]; simp [T.ok,hl,htail,hidx,hx,h.clean]) slot (by rw [code]; rfl)
  exact .red_expr_abort _ _ _ _ take abort free

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Discard.length_written
#print axioms JsProof.JSCert.Source.Discard.element_written
