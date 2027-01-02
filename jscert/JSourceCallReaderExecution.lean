import JSourceCallReaderBinding
import JSourceCallTreeBridge

/-! Compilation and execution for whole expression strings. The receiver
of a leaf is the caller's this value. The initial instance uses the
global object at address 21. All fresh frames are those of the existing
strict call rules. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}
variable {cfg : Input} {st post other : St} {cx : Ctx} {n i : Nat}
  {e f : E .t_expr} {x y : Flow.Val} {out : Out}

def Executes (cfg : Input) (st : St) (cx : Ctx) (s : String) (out : Out) :=
  ∃ e, compile s = some e ∧ Execution.Derives cfg (.expr st cx e out)

def Returns (cfg : Input) (st : St) (cx : Ctx) (s : String) (post : St) (y : Flow.Val) :=
  ∃ out, Executes cfg st cx s out ∧ out.val = DefaultCall.answer post y

theorem compiled (ok : read s = some q) : compile s = some (CallTree.expression q) := by
  rw [compile,ok]; rfl

theorem executes_iff (code : compile s = some e) :
    Executes cfg st cx s out ↔ Execution.Derives cfg (.expr st cx e out) := by
  constructor
  · rintro ⟨other,same,ran⟩
    cases Option.some.inj (code.symm.trans same)
    exact ran
  · exact fun ran => ⟨_,code,ran⟩

theorem returns_iff (code : compile s = some e) :
    Returns cfg st cx s post y ↔ CallTree.Runs cfg st cx e post y := by
  simp only [Returns,CallTree.Runs,executes_iff code]

theorem actual (cfg : Input) (entry : Nested.Entry st cx n x) (ok : read s = some q) :
    ∃ post, CallTree.Evaluated cfg st cx n q x post ∧
      Returns cfg st cx s post (CallTree.value x q) ∧
      (∀ out, Executes cfg st cx s out ↔ out.val = DefaultCall.answer post (CallTree.value x q)) ∧
      ∀ other y, Returns cfg st cx s other y ↔ other = post ∧ y = CallTree.value x q := by
  obtain ⟨post,done⟩ := CallTree.evaluate cfg entry (read_iff.mp ok).valid
  exact ⟨post,done,(returns_iff (compiled ok)).mpr done.ran,
    fun out => (executes_iff (compiled ok)).trans (done.all out),
    fun other y => (returns_iff (compiled ok)).trans (done.iff other y)⟩

theorem outcome (entry : Nested.Entry st cx n x) (ok : read s = some q)
    (run : Returns cfg st cx s post y) :
    y = CallTree.value x q ∧ CallTree.Evaluated cfg st cx n q x post :=
  CallTree.outcome entry (read_iff.mp ok).parse
    (CallTree.compiled (read_iff.mp ok).parse) ((returns_iff (compiled ok)).mp run)

theorem global : Nested.Entry F.state_initial_0 Binding.caller 1 (.object 21) :=
  ⟨Pipe.basis,state_projection.symm ▸ allocation_start,Binding.caller_ctx,Creation.capture,by
    rw [Binding.caller_eq]; rfl⟩

theorem initial (cfg : Input) (ok : read s = some q) :
    ∃ post, Returns cfg F.state_initial_0 Binding.caller s post (CallTree.value (.object 21) q) ∧
      (∀ out, Executes cfg F.state_initial_0 Binding.caller s out ↔
        out.val = DefaultCall.answer post (CallTree.value (.object 21) q)) ∧
      Allocation post.val (1 + 5 * (CallTree.terms q).length) ∧
      Pipeline.Prior F.state_initial_0.val post.val ∧
      CallTree.Recorded post.val (CallTree.sites 1 (.object 21) q) := by
  obtain ⟨post,done,ran,all,_⟩ := actual cfg global ok
  exact ⟨post,ran,all,done.counter,done.prior,done.records⟩

theorem accepted_iff (cfg : Input) (entry : Nested.Entry st cx n x) (s : String) :
    (∃ q, read s = some q) ↔ ∃ out, Executes cfg st cx s out := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨_,_,⟨out,ran,_⟩,_⟩ := actual cfg entry h
    exact ⟨out,ran⟩
  · rintro ⟨_,_,code,_⟩
    obtain ⟨q,h,_⟩ := compile_iff.mp code
    exact ⟨q,read_iff.mpr h⟩

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.compiled
#print axioms JsProof.JSCert.Source.CallReader.executes_iff
#print axioms JsProof.JSCert.Source.CallReader.returns_iff
#print axioms JsProof.JSCert.Source.CallReader.actual
#print axioms JsProof.JSCert.Source.CallReader.outcome
#print axioms JsProof.JSCert.Source.CallReader.global
#print axioms JsProof.JSCert.Source.CallReader.initial
#print axioms JsProof.JSCert.Source.CallReader.accepted_iff
