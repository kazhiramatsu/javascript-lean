import JSourceInvokeAbort

/-! A finite evaluated prefix followed by an abrupt GetValue. The
remaining operand syntax is required to be clean. No evaluation, state
transition or result for any expression of that suffix is assumed. -/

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

inductive Interrupted (cfg : Input) (cx : Ctx) :
    St → List (E .t_expr) → Out → Prop
  | now {st : St} {p : E .t_expr} {raised : Out} {rest : List (E .t_expr)}
      (bad : Stops cfg st cx p raised) (clean : (tree rest).ok = true) :
      Interrupted cfg cx st (p :: rest) raised
  | later {st mid : St} {p : E .t_expr} {v : Flow.Val} {es : List (E .t_expr)} {raised : Out}
      (step : Evaluation cfg st cx p.val mid (.val v))
      (tail : Interrupted cfg cx mid es raised) :
      Interrupted cfg cx st (p :: es) raised

theorem Ordered.interrupt (h : Ordered cfg cx st es post vs)
    (bad : Stops cfg post cx p raised) (clean : (tree rest).ok = true) :
    Interrupted cfg cx st (es ++ p :: rest) raised := by
  induction h with
  | nil => exact .now bad clean
  | cons step _ ih => exact .later step (ih bad)

theorem Interrupted.jump (h : Interrupted cfg cx st es raised) :
    Receiver.Jump raised := by
  induction h with
  | now bad => exact bad.jump
  | later _ _ ih => exact ih

theorem Interrupted.clean (h : Interrupted cfg cx st es raised) : (tree es).ok = true := by
  induction h with
  | now bad clean =>
    simpa only [tree,ls,List.map_cons,T.ok,List.all_cons,bad.clean,Bool.true_and] using clean
  | later step _ ih =>
    simpa only [tree,ls,List.map_cons,T.ok,List.all_cons,step.source.clean,Bool.true_and] using ih

theorem encode (ok : (tree es).ok = true) : (terms es).val = tree es := by
  induction es with
  | nil => exact nil_eq
  | cons p es ih =>
    obtain ⟨head,tail⟩ : p.val.ok = true ∧ (tree es).ok = true := by
      simpa only [tree,ls,List.map_cons,T.ok,List.all_cons,Bool.and_eq_true] using ok
    change op {} "::" [p.val,(terms es).val] = _
    rw [ih tail]
    exact compute_eq r47 (both_ok head tail) rfl

theorem Interrupted.code (h : Interrupted cfg cx st es raised) :
    (terms es).val = tree es := encode h.clean

theorem stop_head (bad : Receiver.Jump raised) (acc : Formal.Values st.val prior)
    (eq : a.val = Formal.argv prior) (ok : (tree rest).ok = true) :
    Execution.Derives cfg (.spec st cx
      (F.spec_list_expr_2_3 a (abnormal .t_value raised) (terms rest)) reply) ↔
      reply = abnormal (.seq .t_value) raised := by
  have code : (F.spec_list_expr_2_3 a (abnormal .t_value raised) (terms rest)).val =
      .node "spec_list_expr_2" [Formal.argv prior,.node "specret_out" [raised.val],tree rest] := by
    change op {} _ [a.val,.node "specret_out" [raised.val],(terms rest).val] = _
    rw [eq,encode ok]
    exact node_eq r771 (three_ok acc.list.2 (by simp [T.ok,bad.clean]) ok)
  apply list_abort bad code
  rw [code,T.ok]
  exact three_ok acc.list.2 (by simp [T.ok,bad.clean]) ok

theorem Interrupted.run (h : Interrupted cfg cx st es raised)
    (acc : Formal.Values st.val prior) (eq : a.val = Formal.argv prior) :
    Execution.Derives cfg (.spec st cx (F.spec_list_expr_1_2 a (terms es))
      (abnormal (.seq .t_value) raised)) := by
  induction h generalizing prior a with
  | now bad ok =>
    exact .red_spec_list_expr_1_cons _ _ _ _ _ _ _ ((bad.iff _).mpr rfl)
      ((stop_head bad.jump acc eq ok).mpr rfl)
  | @later st mid p v es raised step tail ih =>
    have added := snoc (item := step.data) (v := v) acc eq rfl
    exact .red_spec_list_expr_1_cons st cx a (terms es) p _ _ step.run
      (.red_spec_list_expr_2 st mid cx step.data a (terms es) _ (ih (extended acc step) added))

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Ordered.interrupt
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.jump
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.clean
#print axioms JsProof.JSCert.Source.Invoke.encode
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.code
#print axioms JsProof.JSCert.Source.Invoke.stop_head
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.run
