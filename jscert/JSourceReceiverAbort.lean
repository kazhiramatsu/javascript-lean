import JSourceReceiverNormal

/-! Propagate divergence or a valid abrupt object read through GetValue.
    The only non-propagating rule for this continuation expects
    a normal value, which cannot match the supplied output. -/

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


variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {ref : E .t_ref} {entry : E .t_state}

def Receiver.Jump (raised : E .t_out) : Prop :=
  raised.val = atom "out_div" ∨
    ∃ s r, raised.val = done s r ∧ StateOK s ∧ Typed.Invariant.Result s r ∧ Sequence.Abrupt r

theorem Receiver.Jump.clean (h : Receiver.Jump raised) : raised.val.ok = true := by
  rcases h with eq | ⟨_,_,eq,state,well,_⟩
  · exact eq.symm ▸ Outcome.clean .diverged
  exact eq.symm ▸ Outcome.clean (.terminated state well)

theorem Receiver.Jump.abort (h : Receiver.Jump raised) : holds (F.abort_1 raised) := by
  change op {} "abort" [raised.val] = yes
  rcases h with eq | ⟨s,r,eq,state,well,bad⟩
  · rw [eq]
    exact compute_eq r74 (single_ok (atom_clean _)) rfl
  rw [eq]
  exact Sequence.abort_enabled state well bad

theorem Receiver.Jump.selected (h : Receiver.Jump raised)
    (code : req.val = .node "spec_get_value_ref_b_1" [raised.val])
    (run : Execution.Derives cfg (.spec st cx req ans)) :
    ans = abnormal .t_value raised := by
  by_cases same : ActualOut (.spec st cx req ans)
  · obtain ⟨actual,field,link⟩ := same
    rw [code] at field
    change present raised.val = present actual.val at field
    have eq : raised = actual := Subtype.ext (singleton (T.node.inj field).2)
    exact eq.symm ▸ link
  cases run with
  | @infer _ xs rule children =>
    have tag : (payload (.spec st cx req ans)).tag = "spec_get_value_ref_b_1" :=
      congrArg T.tag code
    have restricted := execution_matching rule (by rw [tag]; decide) same
      (i := 37) (by rw [tag]; decide +kernel)
    have view : PropertyRef.Steps.Step cfg .spec_get_value_ref_b_1 (.spec st cx req ans) :=
      PropertyRef.Steps.family37 restricted children code
    cases view with
    | red_spec_ref_get_value_ref_b_1 _ later _ item =>
      rcases h with div | ⟨s,r,eq,_,_,bad⟩
      · let final := (F.res_normal_1 (F.resvalue_value_1 item)).val
        have clash : op {} "out_ter" [later.val,final] = atom "out_div" :=
          (singleton (unwrap r763 code).2).trans div
        rw [compute_eq (v := done later.val (Concrete.normal final))
          r379 (node_inputs clash) rfl] at clash
        exact False.elim ((by decide : ("out_ter" : String) ≠ "out_div") (T.node.inj clash).1)
      have seen := (singleton (unwrap r763 code).2).trans eq
      have normal := (normal_stored seen).2
      rw [normal] at bad
      exact False.elim (bad rfl)

theorem Receiver.Jump.resume (h : Receiver.Jump raised) :
    Execution.Derives cfg (.spec st cx (F.spec_get_value_ref_b_1_1 raised)
      (abnormal .t_value raised)) := by
  have raw : (F.spec_get_value_ref_b_1_1 raised).val =
      .node "spec_get_value_ref_b_1" [raised.val] := node_eq r763 (single_ok h.clean)
  refine .red_spec_abort _ _ _ _ _ ?_ h.abort ?_
  · apply Subtype.ext
    change op {} "out_of_ext_spec" [(F.spec_get_value_ref_b_1_1 raised).val] =
      op {} "Some" [raised.val]
    rw [raw,node_eq r70 (single_ok h.clean)]
    exact compute_eq r377 (single_ok (by simp [T.ok,h.clean])) rfl
  · change ¬ op {} "abort_intercepted_spec" [(F.spec_get_value_ref_b_1_1 raised).val] = yes
    rw [raw,compute_eq (v := no) r77 (single_ok (by simp [T.ok,h.clean])) rfl]
    exact fun h => nomatch h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.Jump.clean
#print axioms JsProof.JSCert.Source.Receiver.Jump.abort
#print axioms JsProof.JSCert.Source.Receiver.Jump.selected
#print axioms JsProof.JSCert.Source.Receiver.Jump.resume
