import JSourceRefTail
import JPreservationSequence

/-! A non-intercepted abrupt result at the last assignment step.
    If a derivation returned another result, strengthened dispatch
    would force the normal-only exit rule, a contradiction. -/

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

theorem ObjectRef.abrupt_only {s q : T}
    (code : e.val = .node "expr_assign_5" [v.val,done s q])
    (bad : Sequence.Abrupt q) (run : Execution.Derives cfg (.expr entry cx e out)) :
    out.val = done s q := by
  by_cases same : ActualOut (.expr entry cx e out)
  · change outAt e.val = present out.val at same
    rw [code] at same
    change present (done s q) = present out.val at same
    exact (singleton (T.node.inj same).2).symm
  cases run with
  | @infer _ xs rule children =>
    have tag : (payload (.expr entry cx e out)).tag = "expr_assign_5" :=
      congrArg T.tag code
    have restricted := execution_matching rule (by rw [tag]; decide) same
      (i := 11) (by rw [tag]; decide +kernel)
    have view : Local.Step cfg .expr_assign_5 (.expr entry cx e out) :=
      Local.family11 restricted children code
    cases view with
    | red_expr_assign_5_return =>
      have normal := (normal_stored (pair_args (unwrap r221 code).2).2).2
      rw [normal] at bad
      exact False.elim (bad rfl)

theorem ObjectRef.abrupt {written : E .t_out} {s q : T}
    (clean : v.val.ok = true) (state : StateOK s) (result : Typed.Invariant.Result s q)
    (bad : Sequence.Abrupt q) (seen : written.val = done s q) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_5_2 v written) out) ↔
      out = written := by
  have ok : written.val.ok = true := seen.symm ▸ Outcome.clean (.terminated state result)
  have code : (F.expr_assign_5_2 v written).val = .node "expr_assign_5" [v.val,written.val] :=
    node_eq r221 (both_ok clean ok)
  refine ⟨fun run => Subtype.ext ((ObjectRef.abrupt_only
    (v:=v) (by rw [code,seen]) bad run).trans seen.symm),?_⟩
  intro eq
  subst out
  apply Execution.Derives.red_expr_abort
  · apply Subtype.ext
    change op {} "out_of_ext_expr" [(F.expr_assign_5_2 v written).val] =
      op {} "Some" [written.val]
    rw [code,node_eq r70 (single_ok ok)]
    exact compute_eq r375 (single_ok (by rw [T.ok]; exact both_ok clean ok)) rfl
  · change op {} "abort" [written.val] = yes
    rw [seen]
    exact Sequence.abort_enabled state result bad
  · change ¬ op {} "abort_intercepted_expr" [(F.expr_assign_5_2 v written).val] = yes
    rw [code,compute_eq (v:=no) r75 (single_ok (by rw [T.ok]; exact both_ok clean ok)) rfl]
    exact fun h => nomatch h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ObjectRef.abrupt_only
#print axioms JsProof.JSCert.Source.ObjectRef.abrupt
