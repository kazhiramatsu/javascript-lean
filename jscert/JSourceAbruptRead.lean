import JSourceSetterChain
import JSourceReceiverExit

/-! When evaluating an operand has already terminated abruptly or diverged,
    GetValue must propagate that outcome without dereferencing anything. -/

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
  {ans : E (.reply .t_value)} {entry : E .t_state} {a : E .t_resvalue}
  {lhs rhs : E .t_expr} {expr : E .t_ext_expr}

theorem Receiver.Jump.operand (h : Receiver.Jump raised)
    (code : req.val = .node "spec_expr_get_value_1" [raised.val])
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
    have tag : (payload (.spec st cx req ans)).tag = "spec_expr_get_value_1" :=
      congrArg T.tag code
    have restricted := execution_matching rule (by rw [tag]; decide) same
      (i := 37) (by rw [tag]; decide +kernel)
    have view : PropertyRef.Steps.Step cfg .spec_expr_get_value_1 (.spec st cx req ans) :=
      PropertyRef.Steps.family37 restricted children code
    cases view with
    | red_spec_expr_get_value_1 _ later _ item =>
      exact False.elim (Setter.no_return (s:=later.val) (r:=item.val) h
        (singleton (unwrap r725 code).2))

theorem Receiver.Jump.get (h : Receiver.Jump raised) :
    Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1_1 raised) ans) ↔
      ans = abnormal .t_value raised := by
  have shape : (F.spec_expr_get_value_1_1 raised).val =
      .node "spec_expr_get_value_1" [raised.val] := node_eq r725 (single_ok h.clean)
  refine ⟨h.operand shape,?_⟩
  rintro rfl
  refine .red_spec_abort _ _ _ _ _ ?_ h.abort ?_
  · apply Subtype.ext
    change op {} "out_of_ext_spec" [(F.spec_expr_get_value_1_1 raised).val] =
      op {} "Some" [raised.val]
    rw [shape,node_eq r70 (single_ok h.clean)]
    exact compute_eq r377 (single_ok (by simp [T.ok,h.clean])) rfl
  · change ¬ op {} "abort_intercepted_spec" [(F.spec_expr_get_value_1_1 raised).val] = yes
    rw [shape,compute_eq (v := no) r77 (single_ok (by simp [T.ok,h.clean])) rfl]
    exact fun h => nomatch h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.Jump.operand
#print axioms JsProof.JSCert.Source.Receiver.Jump.get
