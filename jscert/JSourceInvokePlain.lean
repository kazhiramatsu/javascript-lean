import JSourceInvokeRejected
import JSourceInvokeStop

/-! Calling a fresh empty object. For example ({})({}) first allocates the
callee, then the argument, then the TypeError. The argument effects
are observable despite the rejection. -/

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

def plain (es : List (E .t_expr)) := F.expr_call_2 WithStmt.literal (terms es)

theorem literal_not_eval : F.is_syntactic_eval_1 WithStmt.literal = F.false_0 := by
  apply Subtype.ext
  change op {} _ [WithStmt.literal.val] = _
  rw [WithStmt.literal_eq,false_bit]
  exact compute_eq r301 (single_ok (WithStmt.literal_eq ▸ WithStmt.literal_source.clean)) rfl

theorem plain_eq (ok : (tree es).ok = true) :
    (plain es).val = .node "expr_call" [WithStmt.literal.val,tree es] := by
  change op {} _ [WithStmt.literal.val,(terms es).val] = _
  rw [encode ok]
  exact node_eq r232 (both_ok WithStmt.literal_source.clean ok)

theorem plain_start (created : WithStmt.Prepared st.val n) (ok : (tree es).ok = true) :
    Execution.Derives cfg (.expr st cx (plain es) out) ↔
      Execution.Derives cfg (.expr st cx (getFunction created.store n es) out) := by
  constructor
  · intro run
    have shape : (plain es : Expression).val = .node "expr_call" [WithStmt.literal.val,tree es] :=
      plain_eq ok
    generalize (plain es : Expression) = term at shape run
    cases Local.at_expr_call run shape (quiet rfl) with
    | red_expr_call _ _ fn actuals seen _ built child =>
      obtain ⟨fnEq,items⟩ := pair_args (unwrap r232 shape).2
      have inputEq : actuals = terms es := Subtype.ext (items.trans (encode ok).symm)
      rw [show fn = WithStmt.literal from Subtype.ext fnEq,inputEq,literal_not_eval,
        created.literal_only built fnEq] at child
      exact child
  · intro child
    refine .red_expr_call st cx WithStmt.literal (terms es)
      created.out out (created.literal_iff.mpr rfl) ?_
    rw [literal_not_eval]
    exact child

theorem plain_denied (created : WithStmt.Prepared st.val n)
    (context : Typed.Invariant.Context st.val cx.val)
    (values : Ordered cfg cx created.store es post vs)
    (still : getObj post.val (ArgObject.addr n) = WithStmt.shape)
    (counter : Allocation post.val i) :
    Stops cfg st cx (plain es) (TypeErrorBox.thrown values.final counter) := by
  refine Stops.of_expression ?_ (Receiver.type_error _ _) ?_
  · rw [plain_eq values.clean,T.ok]
    exact both_ok WithStmt.literal_source.clean values.clean
  · intro out
    apply (plain_start created values.clean).trans
    apply values.reject (context.later created.later) created.live _ counter
    rw [still]
    rfl

theorem plain_interrupted (created : WithStmt.Prepared st.val n)
    (context : Typed.Invariant.Context st.val cx.val) {raised : Out}
    (bad : Interrupted cfg cx created.store es raised) :
    Stops cfg st cx (plain es) raised := by
  refine Stops.of_expression ?_ bad.jump (fun _ => (plain_start created bad.clean).trans
    (bad.send created.final (context.later created.later) created.live))
  rw [plain_eq bad.clean,T.ok]
  exact both_ok WithStmt.literal_source.clean bad.clean

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.literal_not_eval
#print axioms JsProof.JSCert.Source.Invoke.plain_eq
#print axioms JsProof.JSCert.Source.Invoke.plain_start
#print axioms JsProof.JSCert.Source.Invoke.plain_denied
#print axioms JsProof.JSCert.Source.Invoke.plain_interrupted
