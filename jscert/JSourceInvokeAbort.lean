import JSourceInvoke
import JSourceAbruptStops

/-! Propagation through the list continuation and the call continuation.
Each ordinary rule in these families requires a normal reply. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}
variable {a : E (.seq .t_value)} {q : E (.request (.seq .t_value))}
  {reply : E (.reply (.seq .t_value))} {item : E .t_value}
variable {raised : Out} {z : T} {suffix : List (E .t_expr)}
open Typed.Routing

theorem abnormal_not_ret {a : Ty} (next : St) (v : E a) :
    (F.ret_2 next v).val ≠ .node "specret_out" [raised.val] := by
  intro clash
  change op {} "ret" [next.val,v.val] = _ at clash
  rw [compute_eq (v := answer next.val v.val) r486 (node_inputs clash) rfl] at clash
  exact (by decide : ("specret_val" : String) ≠ "specret_out") (T.node.inj clash).1

theorem list_abort (h : Receiver.Jump raised)
    (code : q.val = .node "spec_list_expr_2" [x,.node "specret_out" [raised.val],y])
    (valid : q.val.ok = true) :
    Execution.Derives cfg (.spec st cx q reply) ↔ reply = abnormal (.seq .t_value) raised := by
  constructor
  · intro run
    by_cases same : ActualOut (.spec st cx q reply)
    · obtain ⟨actual,field,link⟩ := same
      rw [code] at field
      change present raised.val = present actual.val at field
      have eq : raised = actual := Subtype.ext (singleton (T.node.inj field).2)
      exact eq.symm ▸ link
    cases run with
    | @infer _ xs rule children =>
      have tag : (payload (.spec st cx q reply)).tag = "spec_list_expr_2" := congrArg T.tag code
      have restricted := execution_matching rule (by rw [tag]; decide) same
        (i := 35) (by rw [tag]; decide +kernel)
      have view : Local.Step cfg .spec_list_expr_2 (.spec st cx q reply) :=
        Local.family35 restricted children code
      cases view with
      | red_spec_list_expr_2 _ next _ value =>
        exact False.elim (abnormal_not_ret (raised := raised) next value
          (triple (unwrap r771 code).2).2.1)
  · rintro rfl
    refine .red_spec_abort _ _ _ _ _ ?_ h.abort ?_
    · apply Subtype.ext
      change op {} "out_of_ext_spec" [q.val] = op {} "Some" [raised.val]
      rw [node_eq r70 (single_ok h.clean)]
      exact compute_eq r377 (single_ok valid) (by rw [code]; rfl)
    · change ¬ op {} "abort_intercepted_spec" [q.val] = yes
      rw [compute_eq (v := no) r77 (single_ok valid) (by rw [code]; rfl)]
      exact fun eq => nomatch eq

theorem call_abort (h : Receiver.Jump raised)
    (code : e.val = .node "expr_call_3" [x,y,z,.node "specret_out" [raised.val]])
    (valid : e.val.ok = true) :
    Execution.Derives cfg (.expr st cx e out) ↔ out = raised := by
  constructor
  · intro run
    by_cases same : ActualOut (.expr st cx e out)
    · change outAt e.val = present out.val at same
      rw [code] at same
      change present raised.val = present out.val at same
      exact Subtype.ext (singleton (T.node.inj same).2).symm
    cases run with
    | @infer _ xs rule children =>
      have tag : (payload (.expr st cx e out)).tag = "expr_call_3" := congrArg T.tag code
      have restricted := execution_matching rule (by rw [tag]; decide) same
        (i := 7) (by rw [tag]; decide +kernel)
      have view : Local.Step cfg .expr_call_3 (.expr st cx e out) :=
        Local.family07 restricted children code
      cases view with
      | red_expr_call_3 _ next _ _ _ _ _ argv
      | red_expr_call_3_callable _ _ next _ _ _ _ argv =>
        exact False.elim (abnormal_not_ret (raised := raised) next argv
          (Catch.quad (unwrap r235 code).2).2.2.2)
  · rintro rfl
    refine .red_expr_abort _ _ _ _ ?_ h.abort ?_
    · apply Subtype.ext
      change op {} "out_of_ext_expr" [e.val] = op {} "Some" [_]
      rw [node_eq r70 (single_ok h.clean)]
      exact compute_eq r375 (single_ok valid) (by rw [code]; rfl)
    · change ¬ op {} "abort_intercepted_expr" [e.val] = yes
      rw [compute_eq (v := no) r75 (single_ok valid) (by rw [code]; rfl)]
      exact fun eq => nomatch eq

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.abnormal_not_ret
#print axioms JsProof.JSCert.Source.Invoke.list_abort
#print axioms JsProof.JSCert.Source.Invoke.call_abort
