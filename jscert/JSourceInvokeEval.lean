import JSourceInvokeSource

/-! A successful call is itself an ordinary operand. Its result is
read in the final state of the call, not in the caller's old heap. -/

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
variable {b : Creation.Build st scope cmds source n}

theorem Session.evaluation (h : Session cfg cx b es post vs after) (name : Typed.Invariant.Name source.val) :
    Local.Evaluation cfg st cx (immediate cmds source es).val after (.val (Param.result cmds vs)) := by
  have src := h.ordered.expression cmds name
  have typed := (immediate cmds source es).property
  obtain ⟨state,live⟩ := h.called.final
  have pure := Local.pure_read state (h.context.later h.frame) (execution_projects cfg) live
  exact ⟨b.placed.state,h.context,src,typed,state,h.frame,live,
    h.response.fetch src typed state (.value live) pure⟩

theorem Session.execution (h : Session cfg cx b es post vs after) :
    ∃ out, Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ∧
      out.val = DefaultCall.answer after (Param.result cmds vs) :=
  (h.observed _ _).mpr ⟨rfl,rfl⟩

theorem Session.entry (h : Session cfg cx b es post vs after) (alloc : Allocation post.val i) :
    ∃ lex fresh inner init cells ready,
      Entering.Entry cfg post (pointer n) scope receiver cmds source vs i lex fresh inner init cells ready ∧
      Binding.Complete cfg ready inner cmds vs after ∧
      inner.val = ctx lex.val lex.val undef yes ∧
      lex.val = ls (index i :: scope.val.args) ∧
      F.execution_ctx_this_binding_1 inner = receiver ∧
      Execution.Derives cfg (.expr post cx
        (F.spec_entering_func_code_4 (pointer n) receiver h.ordered.values.terms Entering.readThis)
        (F.out_ter_2 ready receiver)) := by
  obtain ⟨j,lex,fresh,inner,init,cells,ready,entry,done⟩ := h.called
  have same : j = i := index_inj.mp (entry.layout.allocation.counter.symm.trans alloc.counter)
  subst j
  refine ⟨_,_,_,_,_,_,entry,done,?_,entry.layout.path,entry.layout.fields.2.2.1,entry.read rfl⟩
  rw [entry.layout.exactContext,receiver,WithStmt.undef_value]

theorem Session.argument (h : Session cfg cx b es post vs after) (alloc : Allocation post.val i)
    {j : Nat} (hit : vs[j]? = some v) :
    Property.readOwn after.val (ArgObject.addr (i+1)) (.string (ByteIndex.digits j)) =
      some (.fresh v) :=
  (h.called.footprint alloc).contents.read.2.2.2 j v hit

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Session.evaluation
#print axioms JsProof.JSCert.Source.Invoke.Session.execution
#print axioms JsProof.JSCert.Source.Invoke.Session.entry
#print axioms JsProof.JSCert.Source.Invoke.Session.argument
