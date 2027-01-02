import JSourceNestedOrder

/-!
The first step creates the outer closure at n. The inner expression
starts in the resulting state, consumes its own fresh addresses, and
supplies the sole argument for the suspended call. Its frame preserves
the outer closure, so the call dispatches to that same object.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

structure Evaluated (cfg : Input) (st : St) (cx : Ctx) (n : Nat)
    (ps : List Package) (x : Flow.Val) (after : St) : Prop where
  input : Entry st cx n x
  read : Evaluation cfg st cx (term ps).val after (.val (Pipe.apply ps x))
  response : Response cfg st cx (term ps).val (DefaultCall.answer after (Pipe.apply ps x))
  schedule : Schedule cfg st cx ps x after (Pipe.apply ps x)

theorem Evaluated.order (h : Evaluated cfg st cx n ps x after) :
    ∃ mid, Ordered cfg st n ps x mid after := by
  obtain ⟨mid,post,ordered⟩ := Nested.order cfg h.input ps
  obtain ⟨rfl,_⟩ := (ordered.iff _ _ _).mp h.schedule
  exact ⟨_,ordered⟩

theorem Evaluated.prior (h : Evaluated cfg st cx n ps x after) :
    Pipeline.Prior st.val after.val := by
  obtain ⟨_,ordered⟩ := h.order
  exact ordered.prior

theorem Evaluated.counter (h : Evaluated cfg st cx n ps x after) :
    Allocation after.val (n + 5 * ps.length) := by
  obtain ⟨_,ordered⟩ := h.order
  exact ordered.counter

theorem inside (h : Entry st cx n x) (b : Pipe.Build st p n)
    (inner : Evaluated cfg b.result cx (n+2) ps x mid) :
    ∃ post, Invoke.Session cfg cx b [term ps] mid [Pipe.apply ps x] post := by
  have values : Invoke.Ordered cfg cx b.result [term ps] mid [Pipe.apply ps x] :=
    .cons inner.read (.nil inner.read.final)
  exact Invoke.start b h.context h.capture values
    (inner.prior.1 _ b.slots.object) (by change 1 ≤ 10^10; decide)

theorem extend {b : Pipe.Build st p n} (h : Entry st cx n x)
    (name : Invariant.Name (Binding.origin p.text).val)
    (inner : Evaluated cfg b.result cx (n+2) ps x mid)
    (outer : Invoke.Session cfg cx b [term ps] mid [Pipe.apply ps x] after) :
    Evaluated cfg st cx n (ps ++ [p]) x after := by
  refine ⟨h,?_,?_,?_⟩
  · rw [snoc,apply_snoc]
    exact outer.evaluation name
  · rw [snoc,apply_snoc]
    exact outer.response
  · obtain ⟨fns,ready,created,ran⟩ := inner.schedule
    obtain ⟨out,call⟩ := outer.called.exists_run (args := outer.ordered.values.terms) cx rfl
    have last : Pipe.Calls cfg cx Invoke.receiver mid [WithStmt.pointer n] (Pipe.apply ps x)
        after (p.output (Pipe.apply ps x)) :=
      .cons rfl call ((outer.called.iff rfl).mp call) (.nil _ _)
    rw [apply_snoc]
    refine ⟨WithStmt.pointer n :: fns,ready,?_,?_⟩
    · rw [List.reverse_append]
      exact .cons b.run b.answer_eq created
    · rw [List.reverse_cons]
      exact ran.append last

theorem evaluate (cfg : Input) (h : Entry st cx n x) (names : Names ps) :
    ∃ after, Evaluated cfg st cx n ps x after := by
  induction ps using by_outer generalizing st n with
  | base => exact ⟨st,h,h.read cfg,h.response cfg,[],st,.nil _,.nil _ _⟩
  | step ps p ih =>
    obtain ⟨b⟩ := Pipe.create h.basis h.counter p
    have good : Names ps := fun a mem => names a (List.mem_append_left _ mem)
    obtain ⟨mid,inner⟩ := ih (h.inside b) good
    obtain ⟨post,outer⟩ := inside h b inner
    exact ⟨post,extend h (names p (List.mem_append_right _ (.head _))) inner outer⟩

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.Evaluated.order
#print axioms JsProof.JSCert.Source.Nested.Evaluated.prior
#print axioms JsProof.JSCert.Source.Nested.Evaluated.counter
#print axioms JsProof.JSCert.Source.Nested.inside
#print axioms JsProof.JSCert.Source.Nested.extend
#print axioms JsProof.JSCert.Source.Nested.evaluate
