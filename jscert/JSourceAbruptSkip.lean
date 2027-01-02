import JSourceAbruptStops

/-! The assignment continuation cannot use the ordinary PutValue rule
    when its operand has no value. Only propagation remains. -/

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

theorem Stops.skip_put {r : T}
    (code : expr.val = .node "expr_assign_4" [r,.node "specret_out" [raised.val]])
    (run : Execution.Derives cfg (.expr st cx expr out)) :
    out = raised := by
  by_cases same : ActualOut (.expr st cx expr out)
  · change outAt expr.val = Concrete.present out.val at same
    rw [code] at same
    change Concrete.present raised.val = Concrete.present out.val at same
    exact Subtype.ext (singleton (T.node.inj same).2).symm
  cases run with
  | @infer _ xs rule children =>
    have tag : (payload (.expr st cx expr out)).tag = "expr_assign_4" := congrArg T.tag code
    have restricted := execution_matching rule (by rw [tag]; decide) same
      (i := 11) (by rw [tag]; decide +kernel)
    have view : Local.Step cfg .expr_assign_4 (.expr st cx expr out) :=
      Local.family11 restricted children code
    cases view with
    | red_expr_assign_4_put_value _ current _ ref item =>
      have reply : (F.ret_2 current item).val = .node "specret_out" [raised.val] :=
        (pair_args (unwrap r220 code).2).2
      change op {} "ret" [current.val,item.val] = _ at reply
      rw [compute_eq (v := answer current.val item.val) r486 (node_inputs reply) rfl] at reply
      exact False.elim ((by decide : ("specret_val" : String) ≠ "specret_out")
        (T.node.inj reply).1)

theorem Stops.after (h : Receiver.Jump raised) (clean : a.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.expr_assign_4_2 a (abnormal .t_value raised)) out) ↔
      out = raised := by
  let term := F.expr_assign_4_2 a (abnormal .t_value raised)
  have slot : (Concrete.result "normal" a.val).ok = true := by
    simp [Concrete.result,atom,emptyLab,Shape.value_stable a.property clean,T.ok,clean]
  have code : term.val = .node "expr_assign_4"
      [Concrete.result "normal" a.val,.node "specret_out" [raised.val]] := by
    change op {} _ [op {} "res_normal" [a.val],.node "specret_out" [raised.val]] = _
    rw [compute_eq (v := Concrete.result "normal" a.val) r472 (single_ok clean) rfl]
    exact node_eq r220 (both_ok slot (by simp [T.ok,h.clean]))
  have valid : term.val.ok = true := by simp [code,T.ok,h.clean,slot]
  refine ⟨Stops.skip_put code,?_⟩
  rintro rfl
  refine .red_expr_abort _ _ _ _ ?_ h.abort ?_
  · apply Subtype.ext
    change op {} "out_of_ext_expr" [term.val] = op {} "Some" [_]
    rw [node_eq r70 (single_ok h.clean)]
    exact compute_eq r375 (single_ok valid) (by rw [code]; rfl)
  · change ¬ op {} "abort_intercepted_expr" [term.val] = yes
    rw [compute_eq (v := no) r75 (single_ok valid) (by rw [code]; rfl)]
    exact fun eq => nomatch eq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Stops.skip_put
#print axioms JsProof.JSCert.Source.Stops.after
