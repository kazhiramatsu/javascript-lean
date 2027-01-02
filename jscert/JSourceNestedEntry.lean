import JSourceNestedTerm

/-! Put the invocation input in the receiver slot of a strict caller.
The nested anonymous functions close over the ordinary global path.
The function bodies still receive their arguments via the call rules. -/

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

structure Entry (st : St) (cx : Ctx) (n : Nat) (x : Flow.Val) : Prop where
  basis : Pipe.Basis st.val
  counter : Allocation st.val n
  context : Invariant.Context st.val cx.val
  capture : F.execution_ctx_lexical_env_1 cx = Binding.root
  subject : cx.val.atN 2 = .val x

def callerFor (input : Invariant.Value st.val (.val x)) : Ctx :=
  F.execution_ctx_intro_same_3 Binding.root ⟨_,input.typed⟩ F.true_0

theorem caller_value (basis : Pipe.Basis st.val) (input : Invariant.Value st.val (.val x)) :
    (callerFor input).val = ctx rootLex rootLex (.val x) yes := by
  change op {} "execution_ctx_intro_same" [Binding.root.val,.val x,F.true_0.val] = _
  rw [true_bit]
  exact compute_eq r187 (three_ok (basis.root.clean basis.state) input.clean yes_clean) rfl

theorem enter (basis : Pipe.Basis st.val) (counter : Allocation st.val n)
    (input : Invariant.Value st.val (.val x)) : Entry st (callerFor input) n x := by
  have exactContext := caller_value basis input
  have good : Invariant.Context st.val (callerFor input).val := by
    rw [exactContext]
    exact .mk true basis.root basis.root ⟨[],rfl⟩ input
  refine ⟨basis,counter,good,?_,?_⟩
  · apply Subtype.ext
    exact (compute_eq (v := (callerFor input).val.atN 0) r188
      (single_ok (good.clean basis.state)) rfl).trans (by rw [exactContext]; rfl)
  · rw [exactContext]
    rfl

theorem Entry.argument (h : Entry st cx n x) : Invariant.Value st.val (.val x) :=
  h.subject ▸ h.context.receiver

theorem Entry.inside (h : Entry st cx n x) (b : Pipe.Build st p n) :
    Entry b.result cx (n+2) x :=
  ⟨h.basis.later b.keeps.sound b.keeps.later,b.nextIndex,h.context.later b.keeps.later,h.capture,h.subject⟩

theorem this_eq : F.expr_this_0.val = atom "expr_this" :=
  node_eq (k := "expr_this") (xs := []) r277 rfl

theorem Entry.read (h : Entry st cx n x) (cfg : Input) :
    Evaluation cfg st cx (term []).val st (.val x) := by
  change Evaluation cfg st cx F.expr_this_0.val st (.val x)
  rw [this_eq,← h.subject]
  exact evaluated h.basis.state h.context (execution_projects cfg) .receiver

theorem Entry.response (h : Entry st cx n x) (cfg : Input) :
    Response cfg st cx (term []).val (DefaultCall.answer st x) := by
  change Response cfg st cx F.expr_this_0.val (DefaultCall.answer st x)
  rw [this_eq]
  have input : Atom cx.val (atom "expr_this") (.val x) := h.subject ▸ Atom.receiver
  obtain ⟨p,w,code,eq,ran⟩ := input.run h.basis.state h.context
  have live : Invariant.Value st.val w.val := eq.symm ▸ h.argument
  refine ⟨⟨_,_,code,(value_out h.basis.state live).trans (congrArg (normalOut st.val) eq),
    ran.execution cfg⟩,?_⟩
  intro e out d shape
  have result : Agrees st.val cx.val e.val out.val := ((execution_projects cfg).trace d).agrees
  rw [shape] at result
  exact input.predict h.basis.state h.context result

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.caller_value
#print axioms JsProof.JSCert.Source.Nested.enter
#print axioms JsProof.JSCert.Source.Nested.Entry.argument
#print axioms JsProof.JSCert.Source.Nested.Entry.inside
#print axioms JsProof.JSCert.Source.Nested.this_eq
#print axioms JsProof.JSCert.Source.Nested.Entry.read
#print axioms JsProof.JSCert.Source.Nested.Entry.response
