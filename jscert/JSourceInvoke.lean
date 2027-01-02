import JSourceInvokeSend

/-! An immediate call to a strict anonymous FunctionExpression.
First allocate the closure, then read its value, evaluate the operands
in that new store and dispatch from the last operand's post-state.
The expression may be used inside another evaluation context. -/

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

def immediate (cmds : List Param.Command) (source : E .t_string) (es : List (E .t_expr)) :=
  F.expr_call_2 (Creation.anonymous cmds source) (terms es)

def syntaxTree (cmds : List Param.Command) (source : E .t_string) (es : List (E .t_expr)) :=
  T.node "expr_call" [Creation.syntaxTree cmds source,tree es]

theorem expr_clean (cmds : List Param.Command) (ok : source.val.ok = true) :
    (Creation.syntaxTree cmds source).ok = true := by
  unfold Creation.syntaxTree
  rw [T.ok]
  exact three_ok Catch.none_ok Binding.names_ok (Binding.function_ok cmds ok)

theorem code (cmds : List Param.Command) (ok : source.val.ok = true)
    (encoded : (terms es).val = tree es) (clean : (tree es).ok = true) :
    (immediate cmds source es).val = syntaxTree cmds source es := by
  change op {} _ [(Creation.anonymous cmds source).val,(terms es).val] = _
  rw [Creation.anonymous_eq cmds ok,encoded]
  exact node_eq r232 (both_ok (expr_clean cmds ok) clean)

theorem first (b : Creation.Build st scope cmds source n)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (encoded : (terms es).val = tree es) (clean : (tree es).ok = true) :
    Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ↔
      Execution.Derives cfg (.expr st cx (getFunction b.result n es) out) := by
  constructor
  · intro run
    have shape : (immediate cmds source es : Expression).val = syntaxTree cmds source es :=
      code cmds b.spelling encoded clean
    unfold syntaxTree at shape
    generalize (immediate cmds source es : Expression) = term at shape run
    cases Local.at_expr_call run shape (quiet rfl) with
    | red_expr_call _ _ callee actuals seen _ created child =>
      obtain ⟨fnEq,items⟩ := pair_args (unwrap r232 shape).2
      have functionEq : callee = Creation.anonymous cmds source := Subtype.ext
        (fnEq.trans (Creation.anonymous_eq cmds b.spelling).symm)
      have listEq : actuals = terms es := Subtype.ext (items.trans encoded.symm)
      rw [functionEq] at created
      rw [functionEq,listEq,ordinary_syntax cmds b.spelling,
        (b.anonymous_iff capture).mp created] at child
      exact child
  · intro child
    refine .red_expr_call st cx (Creation.anonymous cmds source) (terms es)
      b.answer out ((b.anonymous_iff capture).mpr rfl) ?_
    rw [ordinary_syntax cmds b.spelling]
    exact child

theorem dispatch (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (values : Ordered cfg cx b.result es post vs)
    (call : slot (getObj post.val (ArgObject.addr n)) "object_call_" =
      present (atom "call_default")) :
    Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ↔
      Execution.Derives cfg (.expr post cx
        (F.spec_call_3 (pointer n) receiver values.values.terms) out) :=
  (first b capture values.code values.clean).trans
    (values.send (context.later b.keeps.later) b.slots.object call)

theorem iff (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (values : Ordered cfg cx b.result es post vs)
    (called : DefaultCall.Called cfg post (pointer n) scope receiver cmds source vs after) :
    Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ↔
      out.val = DefaultCall.answer after (Param.result cmds vs) :=
  (dispatch b context capture values called.input.slots.call).trans (called.iff rfl)

theorem response (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (values : Ordered cfg cx b.result es post vs)
    (called : DefaultCall.Called cfg post (pointer n) scope receiver cmds source vs after) :
    Response cfg st cx (syntaxTree cmds source es)
      (DefaultCall.answer after (Param.result cmds vs)) := by
  obtain ⟨_,step⟩ := called.exists_run (args := values.values.terms) cx rfl
  have shape := code cmds b.spelling values.code values.clean
  refine ⟨⟨(immediate cmds source es : Expression),_,shape,(called.iff rfl).mp step,
    (dispatch b context capture values called.input.slots.call).mpr step⟩,?_⟩
  intro e r run tree
  have eq : e = (immediate cmds source es : Expression) := Subtype.ext (tree.trans shape.symm)
  rw [eq] at run
  exact (iff b context capture values called).mp run

theorem agrees (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (values : Ordered cfg cx b.result es post vs)
    (called : DefaultCall.Called cfg post (pointer n) scope receiver cmds source vs after) :
    DefaultCall.Agrees cfg st cx (immediate cmds source es) after cmds vs := by
  apply DefaultCall.agrees
  change Response _ _ _ (immediate cmds source es).val _
  rw [code cmds b.spelling values.code values.clean]
  exact response b context capture values called

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.expr_clean
#print axioms JsProof.JSCert.Source.Invoke.code
#print axioms JsProof.JSCert.Source.Invoke.first
#print axioms JsProof.JSCert.Source.Invoke.dispatch
#print axioms JsProof.JSCert.Source.Invoke.iff
#print axioms JsProof.JSCert.Source.Invoke.response
#print axioms JsProof.JSCert.Source.Invoke.agrees
