import JSourceInvokeTarget

/-! JsPrettyRules.v 1035–1059. A function expression produces a value,
so neither a property nor an environment reference supplies this.
The unique final step invokes spec_call with undefined. -/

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

def selected (st : St) (n : Nat) (args : E (.seq .t_value)) :=
  F.expr_call_5_4 (pointer n) F.false_0 args (F.out_ter_2 st receiver)

def selectThis (n : Nat) (args : E (.seq .t_value)) :=
  F.expr_call_4_4 (callee n) (pointer n) F.false_0 args

theorem Dispatch.lastCode (h : Dispatch st n args) :
    (selected st n args).val = .node "expr_call_5"
      [ArgObject.addr n,no,args.val,normalOut st.val undef] := by
  change op {} _ [ArgObject.addr n,F.false_0.val,args.val,(F.out_ter_2 st receiver).val] = _
  rw [false_bit,undefined_out h.state]
  exact node_eq r237 (Catch.four_ok (pointer_clean _) Binding.no_ok h.clean
    (normal_ok h.state (.primitive .undef)))

theorem Dispatch.last (h : Dispatch st n args) :
    Execution.Derives cfg (.expr st cx (selected st n args) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_call_3 (pointer n) receiver args) out) := by
  constructor
  · intro run
    have code := h.lastCode
    generalize selected st n args = e at run code
    cases Local.at_expr_call_5 run code
        (quiet_normal rfl h.state (.value (.primitive .undef))) with
    | red_expr_call_5_eval =>
      have locEq := (Catch.quad (unwrap r237 code).2).1
      exact False.elim (not_eval n (Subtype.ext locEq.symm))
    | red_expr_call_5_not_eval _ next _ fn _ actuals value _ _ child =>
      obtain ⟨locEq,_,itemsEq,reply⟩ := Catch.quad (unwrap r237 code).2
      obtain ⟨same,item⟩ := Local.received (a := value) (st := next)
        h.state (.primitive .undef) reply
      have stateEq : next = st := Subtype.ext same
      have fnEq : fn = pointer n := Subtype.ext locEq
      have argsEq : actuals = args := Subtype.ext itemsEq
      have recvEq : value = receiver := Subtype.ext (item.trans WithStmt.undef_value.symm)
      rw [stateEq,fnEq,argsEq,recvEq] at child
      exact child
  · exact fun step => .red_expr_call_5_not_eval _ _ _ _ _ _ _ _ (not_eval n) step

theorem Dispatch.thisCode (h : Dispatch st n args) :
    (selectThis n args).val = .node "expr_call_4"
      [result "normal" (ArgObject.addr n),ArgObject.addr n,no,args.val] := by
  change op {} _ [(F.res_normal_1 (callee n)).val,ArgObject.addr n,F.false_0.val,args.val] = _
  rw [result_eq,false_bit]
  have resultOK : Typed.Invariant.Result st.val (result "normal" (ArgObject.addr n)) :=
    .normal (.value (.object h.live))
  exact node_eq r236 (Catch.four_ok (resultOK.clean h.state) (pointer_clean _) Binding.no_ok h.clean)

theorem Dispatch.notRef (h : Dispatch st n args) :
    Execution.Derives cfg (.expr st cx (selectThis n args) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_call_3 (pointer n) receiver args) out) := by
  refine Iff.trans ?_ h.last
  constructor
  · intro run
    have code := h.thisCode
    generalize selectThis n args = e at run code
    have normal : Normal st.val (ArgObject.addr n) := .value (.object h.live)
    cases Local.at_expr_call_4 run code (quiet rfl) with
    | red_expr_call_4_prop _ _ _ _ r _ _ _ _ _ _
    | red_expr_call_4_env _ _ _ _ _ r _ _ _ _ _ _ =>
      exact False.elim (not_reference (r := r) (Local.normal_slot (a := F.resvalue_ref_1 r)
        h.state normal (Catch.quad (unwrap r236 code).2).1))
    | red_expr_call_4_not_ref _ _ _ fn direct actuals _ child =>
      obtain ⟨_,addr,bit,items⟩ := Catch.quad (unwrap r236 code).2
      have fnEq : fn = pointer n := Subtype.ext addr
      have mode : direct = F.false_0 := Subtype.ext (bit.trans false_bit.symm)
      have argsEq : actuals = args := Subtype.ext items
      rw [fnEq,mode,argsEq] at child
      exact child
  · exact fun step => .red_expr_call_4_not_ref st cx (boxed n) _ _ _ _ step

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Dispatch.lastCode
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.last
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.thisCode
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.notRef
