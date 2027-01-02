import JSourceInvokeInitial

/-! The caller evaluates the operand this in its own context.
The callee is a strict function value, so its receiver is undefined
despite the fact that the argument is the global object. -/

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

theorem outer_this (context : Typed.Invariant.Context st.val cx.val)
    (state : StateOK st.val) (cfg : Input) (observed : cx.val.atN 2 = .val v) :
    Ordered cfg cx st [F.expr_this_0] st [v] := by
  have step := Local.evaluated state context (execution_projects cfg) .receiver
  rw [observed] at step
  have seen : F.expr_this_0.val = atom "expr_this" := Entering.read_code
  exact .cons (by rw [seen]; exact step) (.nil state)

theorem caller_this (cfg : Input) :
    ∃ (n : Nat) (b : Creation.Build F.state_initial_0 Binding.root [] (Binding.origin identity) n)
      (after : St),
      Session cfg Binding.caller b [F.expr_this_0] b.result [.object 21] after ∧
      (∀ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller
        (immediate [] (Binding.origin identity) [F.expr_this_0]) out) ↔
        out.val = normalOut after.val (loc 21)) ∧
      (∃ inner fresh lex init cells ready,
        Entering.Entry cfg b.result (pointer n) Binding.root receiver [] (Binding.origin identity)
          [.object 21] (n+2) lex fresh inner init cells ready ∧
        Binding.Complete cfg ready inner [] [.object 21] after ∧
        Binding.caller.val.atN 2 = loc 21 ∧ inner.val.atN 2 = undef ∧
        Binding.caller.val.atN 2 ≠ inner.val.atN 2) ∧
      Property.readOwn after.val (ArgObject.addr (n+3)) (.string (ByteIndex.digits 0)) =
        some (.fresh (.object 21)) := by
  obtain ⟨n,_,placed⟩ := Binding.placement identity []
  obtain ⟨b,_⟩ := Creation.build placed Binding.caller_thrower
  have outer : Binding.caller.val.atN 2 = loc 21 := by rw [Binding.caller_eq]; rfl
  have operands := outer_this (Binding.caller_ctx.later b.keeps.later) b.function.state cfg outer
  obtain ⟨after,session⟩ := start b Binding.caller_ctx Creation.capture operands rfl (by decide)
  obtain ⟨lex,fresh,inner,init,cells,ready,entry,done,shape,_⟩ := session.entry b.nextIndex
  have child : inner.val.atN 2 = undef := by rw [shape]; rfl
  exact ⟨n,b,after,session,fun _ => session.iff,⟨_,_,_,_,_,_,entry,done,outer,child,
    by rw [outer,child]; intro wrong; cases wrong⟩,session.argument b.nextIndex (j := 0) rfl⟩

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.outer_this
#print axioms JsProof.JSCert.Source.Invoke.caller_this
