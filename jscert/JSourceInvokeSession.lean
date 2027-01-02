import JSourceInvoke
import JSiteDataExact

/-! Build a complete call from just a closure construction, operand
evaluations and preservation of this particular closure. The strict
thrower is recoverable from its protected caller accessor. -/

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

structure Session (cfg : Input) (cx : Ctx)
    {st : St} {scope : Local.Path} {cmds : List Param.Command} {source : E .t_string}
    {n : Nat} (b : Creation.Build st scope cmds source n) (es : List (E .t_expr))
    (post : St) (vs : List Flow.Val) (after : St) : Prop where
  context : Typed.Invariant.Context st.val cx.val
  capture : F.execution_ctx_lexical_env_1 cx = scope
  ordered : Ordered cfg cx b.result es post vs
  called : DefaultCall.Called cfg post (pointer n) scope receiver cmds source vs after

theorem thrower (b : Creation.Build st scope cmds source n) : LiveAccessor b.result.val (some 73) := by
  have linked := b.function.state.record_body b.function.heap.found
  have present := b.own.2.2.1
  dsimp only [Property.readOwn] at present
  rw [b.function.heap.found] at present
  have allowed := linked.own (.string ArgObject.caller) Accessor.restricted present
  exact allowed.1

theorem start (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (values : Ordered cfg cx b.result es post vs)
    (same : getObj post.val (pointer n).val = getObj b.result.val (pointer n).val)
    (small : es.length ≤ 10^10) :
    ∃ after, Session cfg cx b es post vs after := by
  have ready : Entering.Ready post (pointer n) scope receiver cmds source vs :=
    ⟨values.final,same.symm ▸ b.slots,b.spelling,undefinedAt _,
      values.frame.accessor _ (thrower b),values.values,ArgObject.decimal (values.length ▸ small)⟩
  obtain ⟨after,run⟩ := DefaultCall.start ready cfg
  exact ⟨after,context,capture,values,run⟩

variable {b : Creation.Build st scope cmds source n}

theorem Session.iff (h : Session cfg cx b es post vs after) :
    Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ↔
      out.val = DefaultCall.answer after (Param.result cmds vs) :=
  Invoke.iff b h.context h.capture h.ordered h.called

theorem Session.response (h : Session cfg cx b es post vs after) :
    Response cfg st cx (immediate cmds source es).val
      (DefaultCall.answer after (Param.result cmds vs)) := by
  rw [code cmds b.spelling h.ordered.code h.ordered.clean]
  exact Invoke.response b h.context h.capture h.ordered h.called

theorem Session.observed (h : Session cfg cx b es post vs after) (other : St) (v : Flow.Val) :
    (∃ out, Execution.Derives cfg (.expr st cx (immediate cmds source es) out) ∧
      out.val = DefaultCall.answer other v) ↔ other = after ∧ v = Param.result cmds vs :=
  DefaultCall.observed (e := immediate cmds source es) h.response other v

theorem Session.agrees (h : Session cfg cx b es post vs after) :
    DefaultCall.Agrees cfg st cx (immediate cmds source es) after cmds vs :=
  Invoke.agrees b h.context h.capture h.ordered h.called

theorem Session.frame (h : Session cfg cx b es post vs after) : Later st.val after.val := by
  obtain ⟨_,alloc⟩ := h.ordered.final.allocation
  exact (b.keeps.later.trans h.ordered.frame).trans (h.called.footprint alloc).later

theorem Session.read (h : Session cfg cx b es post vs after) (live : IsObj (getObj post.val x)) :
    getObj after.val x = getObj post.val x := by
  obtain ⟨_,alloc⟩ := h.ordered.final.allocation
  exact (h.called.footprint alloc).read ((h.ordered.final.domain _).mp live)

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.thrower
#print axioms JsProof.JSCert.Source.Invoke.start
#print axioms JsProof.JSCert.Source.Invoke.Session.iff
#print axioms JsProof.JSCert.Source.Invoke.Session.response
#print axioms JsProof.JSCert.Source.Invoke.Session.observed
#print axioms JsProof.JSCert.Source.Invoke.Session.agrees
#print axioms JsProof.JSCert.Source.Invoke.Session.frame
#print axioms JsProof.JSCert.Source.Invoke.Session.read
