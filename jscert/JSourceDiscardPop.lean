import JSourceDiscardPush

/-! Deleting a property and updating a length both respect earlier abrupt completions. -/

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

theorem Discard.pop_empty (h : Receiver.Jump raised) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_pop_3_empty_2_1 raised) out) ↔
      out = raised := by
  let term := F.spec_call_array_proto_pop_3_empty_2_1 raised
  have code : term.val = .node "spec_call_array_proto_pop_3_empty_2" [raised.val] :=
    node_eq r571 (single_ok h.clean)
  have slot : outAt term.val = Concrete.present raised.val := by rw [code]; rfl
  constructor
  · intro run
    change Execution.Derives cfg (.expr st cx term out) at run
    generalize term = abstractTerm at code slot run
    rcases Discard.invert code (by decide) (by decide +kernel) slot run with ok | step
    · exact ok
    cases step with
    | red_spec_call_array_proto_pop_3_empty_2 _ post _ res normal =>
      exact False.elim (Discard.disjoint (post := post) h normal
        (singleton (unwrap r571 code).2))
  rintro rfl
  obtain ⟨take,abort,free⟩ := Discard.route h
    (by rw [code]; simp [T.ok,h.clean]) slot (by rw [code]; rfl)
  exact .red_expr_abort _ _ _ _ take abort free

theorem Discard.pop_deleted (h : Receiver.Jump raised)
    (hl : l.val.ok = true) (hx : x.val.ok = true) (hy : y.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_pop_3_nonempty_4_4 l x y raised) out) ↔
      out = raised := by
  let term := F.spec_call_array_proto_pop_3_nonempty_4_4 l x y raised
  have code : term.val = .node "spec_call_array_proto_pop_3_nonempty_4" [l.val,x.val,y.val,raised.val] :=
    node_eq r575 (Catch.four_ok hl hx hy h.clean)
  have slot : outAt term.val = Concrete.present raised.val := by rw [code]; rfl
  constructor
  · intro run
    change Execution.Derives cfg (.expr st cx term out) at run
    generalize term = abstractTerm at code slot run
    rcases Discard.invert code (by decide) (by decide +kernel) slot run with ok | step
    · exact ok
    cases step with
    | red_spec_call_array_proto_pop_3_nonempty_4 _ post _ _ _ _ _ _ res normal _ _ =>
      exact False.elim (Discard.disjoint (post := post) h normal
        (singleton (List.cons.inj (List.cons.inj (List.cons.inj (unwrap r575 code).2).2).2).2))
  rintro rfl
  obtain ⟨take,abort,free⟩ := Discard.route h
    (by rw [code]; simp [T.ok,hl,hx,hy,h.clean]) slot (by rw [code]; rfl)
  exact .red_expr_abort _ _ _ _ take abort free

theorem Discard.pop_written (h : Receiver.Jump raised) (hx : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_pop_3_nonempty_5_2 x raised) out) ↔
      out = raised := by
  let term := F.spec_call_array_proto_pop_3_nonempty_5_2 x raised
  have code : term.val = .node "spec_call_array_proto_pop_3_nonempty_5" [x.val,raised.val] :=
    node_eq r576 (both_ok hx h.clean)
  have slot : outAt term.val = Concrete.present raised.val := by rw [code]; rfl
  constructor
  · intro run
    change Execution.Derives cfg (.expr st cx term out) at run
    generalize term = abstractTerm at code slot run
    rcases Discard.invert code (by decide) (by decide +kernel) slot run with ok | step
    · exact ok
    cases step with
    | red_spec_call_array_proto_pop_3_nonempty_5 _ post _ _ res normal =>
      exact False.elim (Discard.disjoint (post := post) h normal
        ((pair_args (unwrap r576 code).2).2))
  rintro rfl
  obtain ⟨take,abort,free⟩ := Discard.route h
    (by rw [code]; simp [T.ok,hx,h.clean]) slot (by rw [code]; rfl)
  exact .red_expr_abort _ _ _ _ take abort free

theorem Discard.literal_length (h : Receiver.Jump raised) (hl : l.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.expr_array_add_length_4_2 l raised) out) ↔
      out = raised := by
  let term := F.expr_array_add_length_4_2 l raised
  have code : term.val = .node "expr_array_add_length_4" [l.val,raised.val] :=
    node_eq r214 (both_ok hl h.clean)
  have slot : outAt term.val = Concrete.present raised.val := by rw [code]; rfl
  constructor
  · intro run
    change Execution.Derives cfg (.expr st cx term out) at run
    generalize term = abstractTerm at code slot run
    rcases Discard.invert code (by decide) (by decide +kernel) slot run with ok | step
    · exact ok
    cases step with
    | red_expr_array_add_length_4 _ post _ _ res normal =>
      exact False.elim (Discard.disjoint (post := post) h normal
        ((pair_args (unwrap r214 code).2).2))
  rintro rfl
  obtain ⟨take,abort,free⟩ := Discard.route h
    (by rw [code]; simp [T.ok,hl,h.clean]) slot (by rw [code]; rfl)
  exact .red_expr_abort _ _ _ _ take abort free

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Discard.pop_empty
#print axioms JsProof.JSCert.Source.Discard.pop_deleted
#print axioms JsProof.JSCert.Source.Discard.pop_written
#print axioms JsProof.JSCert.Source.Discard.literal_length
