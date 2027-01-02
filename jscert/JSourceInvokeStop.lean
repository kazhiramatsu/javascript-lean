import JSourceInvokeSkip

/-! Failure while evaluating arguments bypasses the callable check,
strict activation and body, including for a freshly created closure. -/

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

theorem Interrupted.send (h : Interrupted cfg cx st es raised)
    (state : StateOK st.val) (context : Typed.Invariant.Context st.val cx.val)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    Execution.Derives cfg (.expr mid cx (getFunction st n es) out) ↔ out = raised := by
  apply (read_target state h.code h.clean context live).trans
  apply (Invoke.request (answerList := abnormal (.seq .t_value) raised)
    (cfg := cfg) (cx := cx) (fun _ => h.iff) state h.code h.clean live).trans
  have resultOK : Typed.Invariant.Result st.val (result "normal" (ArgObject.addr n)) :=
    .normal (.value (.object live))
  have shape : (F.expr_call_3_4 (callee n) (boxed n) F.false_0
      (abnormal (.seq .t_value) raised)).val = .node "expr_call_3"
      [result "normal" (ArgObject.addr n),ArgObject.addr n,no,.node "specret_out" [raised.val]] := by
    change op {} _ [(F.res_normal_1 (callee n)).val,(boxed n).val,F.false_0.val,
      .node "specret_out" [raised.val]] = _
    rw [result_eq,boxed_value,false_bit]
    exact node_eq r235 (Catch.four_ok (resultOK.clean state) (pointer_clean _) Binding.no_ok
      (by simp [T.ok,h.jump.clean]))
  apply call_abort h.jump shape
  rw [shape,T.ok]
  exact Catch.four_ok (resultOK.clean state) (pointer_clean _) Binding.no_ok (by simp [T.ok,h.jump.clean])

theorem abort (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (h : Interrupted cfg cx b.result es raised) :
    Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ↔ out = raised :=
  (first b capture h.code h.clean).trans
    (h.send b.function.state (context.later b.keeps.later) b.slots.object)

theorem stopped (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (h : Interrupted cfg cx b.result es raised) :
    Stops cfg st cx (immediate cmds source es) raised := by
  refine Stops.of_expression ?_ h.jump (fun _ => abort b context capture h)
  rw [code cmds b.spelling h.code h.clean]
  unfold syntaxTree
  rw [T.ok]
  exact both_ok (expr_clean cmds b.spelling) h.clean

theorem prefix_abort (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (before : Ordered cfg cx b.result es post vs)
    (bad : Stops cfg post cx p raised) (unseen : (tree rest).ok = true) :
    Execution.Derives cfg (.expr st cx (immediate cmds source (es ++ p :: rest)) out) ↔
      out = raised :=
  abort b context capture (before.interrupt bad unseen)

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Interrupted.send
#print axioms JsProof.JSCert.Source.Invoke.abort
#print axioms JsProof.JSCert.Source.Invoke.stopped
#print axioms JsProof.JSCert.Source.Invoke.prefix_abort
