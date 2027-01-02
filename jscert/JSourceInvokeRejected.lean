import JSourceInvokeFresh
import JSourceReceiverApply

/-! The object callee may lack a call method. The callable check uses
the state after all operands and the new TypeError is allocated there. -/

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

theorem not_callable (state : StateOK st.val)
    (absentSlot : slot (getObj st.val (ArgObject.addr n)) "object_call_" = absent) :
    ¬ holds (F.is_callable_2 st (pointer n)) := by
  change ¬ op {} "is_callable" [st.val,(boxed n).val] = yes
  rw [boxed_value]
  rw [compute_eq (v := flag ((callSlot st.val (ArgObject.addr n)).tag == "Some"))
    r300 (both_ok state.clean (pointer_clean _)) rfl]
  change flag ((slot (getObj st.val (ArgObject.addr n)) "object_call_").tag == "Some") ≠ yes
  rw [absentSlot]
  exact fun eq => nomatch eq

theorem rejected (state : StateOK st.val) (live : IsObj (getObj st.val (ArgObject.addr n)))
    (missing : slot (getObj st.val (ArgObject.addr n)) "object_call_" = absent)
    (clean : args.val.ok = true) (counter : Allocation st.val i) :
    Execution.Derives cfg (.expr mid cx (checkCall st n args) out) ↔
      out = TypeErrorBox.thrown state counter := by
  have blocked := not_callable state missing
  constructor
  · intro run
    have shape := checked state live clean
    generalize checkCall st n args = term at run shape
    cases Local.at_expr_call_3 run shape (quiet rfl) with
    | red_expr_call_3 _ next _ _ _ item _ _ _ child =>
      have same : next = st := Subtype.ext (read_answer (Catch.quad (unwrap r235 shape).2).2.2.2).1
      rw [same] at child
      exact (TypeErrorBox.iff state counter).mp child
    | red_expr_call_3_callable fn _ next _ _ _ _ _ test _ =>
      obtain ⟨_,target,_,reply⟩ := Catch.quad (unwrap r235 shape).2
      have same : next = st := Subtype.ext (read_answer reply).1
      have fnEq : fn = pointer n := Subtype.ext (WithStmt.read_as r1015 rfl target)
      rw [same,fnEq] at test
      exact False.elim (blocked test)
  · intro eq
    exact .red_expr_call_3 mid st cx out (callee n) (boxed n) F.false_0 args
      (Or.inr ⟨_,rfl,blocked⟩) ((TypeErrorBox.iff state counter).mpr eq)

theorem Ordered.reject (h : Ordered cfg cx st es post vs)
    (context : Typed.Invariant.Context st.val cx.val)
    (live : IsObj (getObj st.val (ArgObject.addr n)))
    (missing : slot (getObj post.val (ArgObject.addr n)) "object_call_" = absent)
    (counter : Allocation post.val i) :
    Execution.Derives cfg (.expr mid cx (getFunction st n es) out) ↔
      out = TypeErrorBox.thrown h.final counter :=
  (h.get context live).trans ((h.feed live).trans
    (rejected h.final (h.frame.object _ live) missing h.values.list.2 counter))

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.not_callable
#print axioms JsProof.JSCert.Source.Invoke.rejected
#print axioms JsProof.JSCert.Source.Invoke.Ordered.reject
