import JSourceInvokeReceiver

/-! Resolve callability only after the argument-list reply has
determined the current heap. The preceding store need not be the same. -/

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

def checkCall (st : St) (n : Nat) (args : E (.seq .t_value)) :=
  F.expr_call_3_4 (callee n) (boxed n) F.false_0 (F.ret_2 st args)

theorem checked (state : StateOK st.val) (live : IsObj (getObj st.val (ArgObject.addr n)))
    (clean : args.val.ok = true) :
    (checkCall st n args).val = .node "expr_call_3"
      [result "normal" (ArgObject.addr n),ArgObject.addr n,no,answer st.val args.val] := by
  change op {} _ [(F.res_normal_1 (callee n)).val,(boxed n).val,F.false_0.val,
    op {} "ret" [st.val,args.val]] = _
  rw [result_eq,boxed_value,false_bit,compute_eq (v := answer st.val args.val)
    r486 (both_ok state.clean clean) rfl]
  have good : Typed.Invariant.Result st.val (result "normal" (ArgObject.addr n)) :=
    .normal (.value (.object live))
  exact node_eq r235 (Catch.four_ok (good.clean state) (pointer_clean _) Binding.no_ok
    (by unfold answer; rw [T.ok]; exact both_ok state.clean clean))

theorem Dispatch.code (h : Dispatch st n args) :
    (checkCall st n args).val = .node "expr_call_3"
      [result "normal" (ArgObject.addr n),ArgObject.addr n,no,answer st.val args.val] :=
  checked h.state h.live h.clean

theorem Dispatch.iff (h : Dispatch st n args) :
    Execution.Derives cfg (.expr mid cx (checkCall st n args) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_call_3 (pointer n) receiver args) out) := by
  refine Iff.trans ?_ h.notRef
  constructor
  · intro run
    have shape := h.code
    generalize checkCall st n args = e at run shape
    cases Local.at_expr_call_3 run shape (quiet rfl) with
    | red_expr_call_3 _ next _ _ _ item _ _ err _ =>
      obtain ⟨_,target,_,reply⟩ := Catch.quad (unwrap r235 shape).2
      have same : next = st := Subtype.ext (read_answer reply).1
      rw [same] at err
      exact False.elim (h.exclude (x := item) target err)
    | red_expr_call_3_callable fn _ next _ _ original direct actuals _ child =>
      obtain ⟨prev,target,mode,reply⟩ := Catch.quad (unwrap r235 shape).2
      obtain ⟨same,input⟩ := read_answer reply
      have slot : original = callee n := Subtype.ext
        ((Local.normal_slot (a := original) h.state (.value (.object h.live)) prev).trans
          (callee_eq n).symm)
      have fnEq : fn = pointer n := Subtype.ext (WithStmt.read_as r1015 rfl target)
      have bit : direct = F.false_0 := Subtype.ext (mode.trans false_bit.symm)
      have argsEq : actuals = args := Subtype.ext input
      rw [show next = st from Subtype.ext same,slot,fnEq,bit,argsEq] at child
      exact child
  · exact fun child => .red_expr_call_3_callable (pointer n) mid st cx out (callee n)
      F.false_0 args h.callable child

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.checked
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.code
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.iff
