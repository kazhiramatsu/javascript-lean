import JSourceInvokeRead

/-! Eliminate the argument continuation while retaining the state
after the last operand. The [[Call]] slot is consulted there. -/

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

theorem arg_code (state : StateOK st.val)
    (encoded : (terms es).val = tree es) (ok : (tree es).ok = true)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    (getArguments st n es).val = .node "expr_call_2"
      [result "normal" (ArgObject.addr n),no,tree es,answer st.val (ArgObject.addr n)] := by
  change op {} _ [(F.res_normal_1 (callee n)).val,F.false_0.val,(terms es).val,
    (F.ret_2 st (boxed n)).val] = _
  rw [result_eq,false_bit,encoded,ret_value state (callee_value live),boxed_value]
  have good : Typed.Invariant.Result st.val (result "normal" (ArgObject.addr n)) :=
    .normal (.value (.object live))
  exact node_eq r234 (Catch.four_ok (good.clean state) Binding.no_ok ok
    (by unfold answer; rw [T.ok]; exact both_ok state.clean (pointer_clean _)))

theorem request {answerList : E (.reply (.seq .t_value))} (exactly : ∀ seen,
    Execution.Derives cfg (.spec st cx (F.spec_list_expr_1 (terms es)) seen) ↔ seen = answerList)
    (state : StateOK st.val)
    (encoded : (terms es).val = tree es) (ok : (tree es).ok = true)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    Execution.Derives cfg (.expr st cx (getArguments st n es) out) ↔
      Execution.Derives cfg (.expr st cx (F.expr_call_3_4 (callee n) (boxed n) F.false_0 answerList) out) := by
  constructor
  · intro run
    have shape := arg_code state encoded ok live
    generalize getArguments st n es = term at shape run
    cases Local.at_expr_call_2 run shape (quiet rfl) with
    | red_expr_call_2 _ next _ source item actuals direct reply _ read child =>
      obtain ⟨target,mode,items,result⟩ := Catch.quad (unwrap r234 shape).2
      obtain ⟨same,addr⟩ := read_answer result
      have stateEq : next = st := Subtype.ext same
      have itemEq : item = boxed n := Subtype.ext (addr.trans (boxed_value _).symm)
      have slot : source = callee n := Subtype.ext
        ((Local.normal_slot (a := source) state (.value (.object live)) target).trans
          (callee_eq n).symm)
      have modeEq : direct = F.false_0 := Subtype.ext (mode.trans false_bit.symm)
      have argsEq : actuals = terms es := Subtype.ext (items.trans encoded.symm)
      rw [stateEq,argsEq] at read
      have replyEq := (exactly reply).mp read
      rw [stateEq,slot,itemEq,modeEq,replyEq] at child
      exact child
  · exact fun child => .red_expr_call_2 st st cx (callee n) (boxed n) (terms es)
      F.false_0 answerList out ((exactly answerList).mpr rfl) child

theorem Ordered.argCode (h : Ordered cfg cx st es post vs) (live : IsObj (getObj st.val (ArgObject.addr n))) :
    (getArguments st n es).val = .node "expr_call_2"
      [result "normal" (ArgObject.addr n),no,tree es,answer st.val (ArgObject.addr n)] :=
  arg_code h.initial h.code h.clean live

theorem Ordered.feed (h : Ordered cfg cx st es post vs)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    Execution.Derives cfg (.expr st cx (getArguments st n es) out) ↔
      Execution.Derives cfg (.expr st cx (checkCall post n h.values.terms) out) := by
  refine Invoke.request (answerList := F.ret_2 post h.values.terms) ?_ h.initial h.code h.clean live
  intro reply
  exact ⟨fun read => Subtype.ext ((h.iff.mp read).trans (returned h.final h.values rfl).symm),
    fun eq => eq.symm ▸ h.run⟩

theorem Ordered.send (h : Ordered cfg cx st es post vs)
    (context : Typed.Invariant.Context st.val cx.val)
    (live : IsObj (getObj st.val (ArgObject.addr n)))
    (call : slot (getObj post.val (ArgObject.addr n)) "object_call_" =
      present (atom "call_default")) :
    Execution.Derives cfg (.expr mid cx (getFunction st n es) out) ↔
      Execution.Derives cfg (.expr post cx (F.spec_call_3 (pointer n) receiver h.values.terms) out) := by
  have dispatch : Dispatch post n h.values.terms :=
    ⟨h.final,h.frame.object _ live,call,h.values.list.2⟩
  exact (h.get context live).trans ((h.feed live).trans dispatch.iff)

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.arg_code
#print axioms JsProof.JSCert.Source.Invoke.request
#print axioms JsProof.JSCert.Source.Invoke.Ordered.argCode
#print axioms JsProof.JSCert.Source.Invoke.Ordered.feed
#print axioms JsProof.JSCert.Source.Invoke.Ordered.send
