import JSourceRefPut

/-! Capture the successful right evaluation separately from the result
    of writing. A normally completed Put returns an empty slot. The
    assignment expression itself returns the right-hand value. -/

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

theorem ObjectRef.same_slot {x : E .t_resvalue} (target : a.val.ok = true)
    (h : (F.res_normal_1 x).val = result "normal" a.val) : x = a := by
  change op {} "res_normal" [x.val] = _ at h
  have ok := node_inputs h
  rw [compute_eq (v := result "normal" x.val) r472 ok rfl] at h
  have same : Concrete.asVal x.val = Concrete.asVal a.val := (triple (T.node.inj h).2).2.1
  have clean : x.val.ok = true := by simpa using ok
  rw [Shape.value_stable x.property clean,Shape.value_stable a.property target] at same
  exact Subtype.ext same

theorem ObjectRef.after_rhs (state : StateOK st.val) (target : a.val.ok = true)
    (value : v.val.ok = true) :
    (F.expr_assign_4_2 a (F.ret_2 st v)).val =
      .node "expr_assign_4" [result "normal" a.val,answer st.val v.val] := by
  change op {} _ [op {} "res_normal" [a.val],(F.ret_2 st v).val] = _
  have rhs : (F.ret_2 st v).val = answer st.val v.val :=
    compute_eq (k := "ret") r486 (both_ok state.clean value) rfl
  rw [rhs,compute_eq (v := result "normal" a.val) r472
    (single_ok target) rfl]
  have slot : (result "normal" a.val).ok = true := by
    simp [result,atom,emptyLab,Shape.value_stable a.property target,T.ok,target]
  exact node_eq r220 (both_ok slot (by rw [answer,T.ok]; exact both_ok state.clean value))

theorem ObjectRef.split (state : StateOK st.val) (target : a.val.ok = true)
    (value : v.val.ok = true) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_4_2 a (F.ret_2 st v)) out) ↔
      ∃ written, Execution.Derives cfg (.expr st cx (F.spec_put_value_2 a v) written) ∧
        Execution.Derives cfg (.expr st cx (F.expr_assign_5_2 v written) out) := by
  refine ⟨fun run => ?_,by rintro ⟨_,put,tail⟩; exact .red_expr_assign_4_put_value _ _ _ _ _ _ _ put tail⟩
  have code := ObjectRef.after_rhs state target value
  generalize F.expr_assign_4_2 a (F.ret_2 st v) = e at code run
  cases Local.at_expr_assign_4 run code (quiet rfl) with
  | red_expr_assign_4_put_value _ current _ x item o _ put tail =>
    obtain ⟨chosen,reply⟩ := pair_args (unwrap r220 code).2
    obtain ⟨when_,rhs⟩ := read_answer reply
    rw [show item = v from Subtype.ext rhs] at put tail
    rw [show x = a from ObjectRef.same_slot target chosen,
        show current = st from Subtype.ext when_] at put
    rw [show current = st from Subtype.ext when_] at tail
    exact ⟨o,put,tail⟩

theorem ObjectRef.complete {written : E .t_out}
    (state : StateOK post.val) (value : v.val.ok = true)
    (normal : written.val = normalOut post.val emptyRV) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_5_2 v written) out) ↔
      out = F.out_ter_2 post v := by
  constructor
  · intro step
    have code : (F.expr_assign_5_2 v written).val =
        .node "expr_assign_5" [v.val,normalOut post.val emptyRV] := by
      change op {} _ [v.val,written.val] = _
      rw [normal]
      exact node_eq r221 (both_ok value (Outcome.clean (.terminated state (.normal .empty))))
    generalize F.expr_assign_5_2 v written = e at code step
    cases Local.at_expr_assign_5 step code (quiet_normal rfl state .empty) with
    | red_expr_assign_5_return _ next _ _ item =>
      obtain ⟨right,seen⟩ := pair_args (unwrap r221 code).2
      rw [show item = v from Subtype.ext right,show next = post from Subtype.ext (read_normal seen).1]
  · intro eq
    let empty : E .t_resvalue := ⟨emptyRV,(Normal.empty (s := post.val)).typed state⟩
    have prior : written = F.out_ter_2 post empty := Subtype.ext (normal.trans (emit_normal state .empty).symm)
    rw [prior,eq]
    exact .red_expr_assign_5_return _ _ _ _ _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ObjectRef.same_slot
#print axioms JsProof.JSCert.Source.ObjectRef.after_rhs
#print axioms JsProof.JSCert.Source.ObjectRef.split
#print axioms JsProof.JSCert.Source.ObjectRef.complete
