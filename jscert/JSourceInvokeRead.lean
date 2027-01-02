import JSourceInvokeDispatch

/-! Steps 2 and 3 of Call. GetValue on a fresh function is a pure
read, but argument evaluation can change the store. Preserve that
distinction when moving between the continuation judgments. -/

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

def getFunction (st : St) (n : Nat) (es : List (E .t_expr)) :=
  F.expr_call_1_3 (F.out_ter_2 st (callee n)) F.false_0 (terms es)

def getArguments (st : St) (n : Nat) (es : List (E .t_expr)) :=
  F.expr_call_2_4 (callee n) F.false_0 (terms es) (F.ret_2 st (boxed n))

theorem callee_value (live : IsObj (getObj st.val (ArgObject.addr n))) :
    Typed.Invariant.Value st.val (boxed n).val := by
  rw [boxed_value]
  exact .object live

theorem get_value (state : StateOK st.val) (context : Typed.Invariant.Context st.val cx.val)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    ∀ reply, Execution.Derives cfg (.spec st cx (F.spec_get_value_1 (callee n)) reply) ↔
      reply = F.ret_2 st (boxed n) := by
  have read := Local.pure_read state context (execution_projects cfg)
    (show Typed.Invariant.Value st.val (ArgObject.addr n) from .object live)
  have shape : (F.spec_get_value_1 (callee n)).val =
      .node "spec_get_value" [ArgObject.addr n] := by
    change op {} _ [(callee n).val] = _
    rw [callee_eq]
    exact node_eq r762 (single_ok (pointer_clean _))
  have replyEq : (F.ret_2 st (boxed n)).val = answer st.val (ArgObject.addr n) :=
    (ret_value state (callee_value live)).trans (congrArg (answer st.val) (boxed_value n))
  intro reply
  rw [read.iff shape]
  exact ⟨fun eq => Subtype.ext (eq.trans replyEq.symm),fun eq => eq.symm ▸ replyEq⟩

theorem read_code (state : StateOK st.val)
    (encoded : (terms es).val = tree es) (ok : (tree es).ok = true)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    (getFunction st n es).val =
      .node "expr_call_1" [normalOut st.val (ArgObject.addr n),no,tree es] := by
  change op {} _ [(F.out_ter_2 st (callee n)).val,F.false_0.val,(terms es).val] = _
  have v := callee_value (st := st) live
  rw [callee,value_out state v,boxed_value,false_bit,encoded]
  exact node_eq r233 (three_ok (normal_ok state (.object live)) Binding.no_ok ok)

theorem read_target (state : StateOK st.val)
    (encoded : (terms es).val = tree es) (ok : (tree es).ok = true)

    (context : Typed.Invariant.Context st.val cx.val)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    Execution.Derives cfg (.expr mid cx (getFunction st n es) out) ↔
      Execution.Derives cfg (.expr st cx (getArguments st n es) out) := by
  constructor
  · intro run
    have shape := read_code state encoded ok live
    generalize getFunction st n es = term at shape run
    cases Local.at_expr_call_1 run shape
        (quiet_normal rfl state (.value (.object live))) with
    | red_expr_call_1 _ next _ item direct actuals reply _ read child =>
      obtain ⟨target,mode,items⟩ := triple (unwrap r233 shape).2
      obtain ⟨same,value⟩ := Shape.read_slot item.property (.value (.object live)) state target
      have stateEq : next = st := Subtype.ext same
      have targetEq : item = callee n := Subtype.ext (value.trans (callee_eq _).symm)
      have modeEq : direct = F.false_0 := Subtype.ext (mode.trans false_bit.symm)
      have inputEq : actuals = terms es := Subtype.ext (items.trans encoded.symm)
      rw [stateEq,targetEq] at read
      rw [stateEq,targetEq,modeEq,inputEq,(get_value state context live reply).mp read] at child
      exact child
  · exact fun child => .red_expr_call_1 mid st cx (callee n) F.false_0 (terms es)
      (F.ret_2 st (boxed n)) out ((get_value state context live _).mpr rfl) child

theorem Ordered.getCode (h : Ordered cfg cx st es post vs) (live : IsObj (getObj st.val (ArgObject.addr n))) :
    (getFunction st n es).val =
      .node "expr_call_1" [normalOut st.val (ArgObject.addr n),no,tree es] :=
  read_code h.initial h.code h.clean live

theorem Ordered.get (h : Ordered cfg cx st es post vs)
    (context : Typed.Invariant.Context st.val cx.val)
    (live : IsObj (getObj st.val (ArgObject.addr n))) :
    Execution.Derives cfg (.expr mid cx (getFunction st n es) out) ↔
      Execution.Derives cfg (.expr st cx (getArguments st n es) out) :=
  read_target h.initial h.code h.clean context live

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.callee_value
#print axioms JsProof.JSCert.Source.Invoke.get_value
#print axioms JsProof.JSCert.Source.Invoke.read_code
#print axioms JsProof.JSCert.Source.Invoke.read_target
#print axioms JsProof.JSCert.Source.Invoke.Ordered.getCode
#print axioms JsProof.JSCert.Source.Invoke.Ordered.get
