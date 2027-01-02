import JSourceCallReaderRecords

/-! Agreement on the result of an accepted expression. The checked and
unchecked Flow machines restore the caller world. JSCert retains all
newly allocated private state, recorded separately in Evaluated. -/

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
variable {world final : Flow.World} {result : Flow.Reply}

def Observed (cfg : Input) (st : St) (cx : Ctx) (s : String)
    (world final : Flow.World) (answer : Flow.Reply) : Prop :=
  ∃ post y, Returns cfg st cx s post y ∧ answer = .ok y ∧ final = world

theorem observed_iff (code : compile s = some e) :
    Observed cfg st cx s world final result ↔
      CallTree.Matches cfg st cx e world final result := by
  simp only [Observed,CallTree.Matches,returns_iff code]

theorem flow_iff (cfg : Input) (entry : Nested.Entry st cx n x)
    (ok : read s = some q) (checked : Bool) (world final : Flow.World) (answer : Flow.Reply) :
    Flow.Runs (Pipeline.machine (CallTree.terms q) checked) (CallTree.program q x)
      world answer final ↔ Observed cfg st cx s world final answer := by
  have link := (read_iff.mp ok).parse
  exact (CallTree.flow_iff cfg entry link (CallTree.compiled link) checked world final answer).trans
    (observed_iff (compiled ok)).symm

theorem executable (cfg : Input) (entry : Nested.Entry st cx n x)
    (ok : read s = some q) (world : Flow.World) :
    ∃ k, ∀ fuel ≥ k, ∀ answer final,
      Flow.run (Flow.expand (CallTree.moduleFor q)) fuel (CallTree.program q x) world =
        .done answer final ↔ Observed cfg st cx s world final answer := by
  have link := (read_iff.mp ok).parse
  obtain ⟨k,large⟩ := CallTree.executable cfg entry link (CallTree.compiled link) world
  exact ⟨k,fun fuel enough answer final =>
    (large fuel enough answer final).trans (observed_iff (compiled ok)).symm⟩

theorem observed_exact (entry : Nested.Entry st cx n x)
    (ok : read s = some q) (seen : Observed cfg st cx s world final result) :
    result = .ok (CallTree.value x q) ∧ final = world ∧
    ∃ post, CallTree.Evaluated cfg st cx n q x post ∧
      Allocation post.val (n + 5 * (CallTree.terms q).length) ∧
      (∀ i, IsObj (getObj st.val i) → getObj post.val i = getObj st.val i) ∧
      ∀ a ∈ CallTree.sites n x q, CallTree.Record post.val a ∧
        Nested.spelling (getObj post.val (WithStmt.pointer a.fn).val) =
          (Binding.origin (moduleText a.source.cmds)).val := by
  obtain ⟨post,y,run,rfl,rfl⟩ := seen
  obtain ⟨value,done⟩ := outcome entry ok run
  exact ⟨congrArg Except.ok value,rfl,post,done,done.counter,done.prior.1,fun _ h =>
    ⟨(site entry ok run h).1,(site entry ok run h).2.1⟩⟩

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.observed_iff
#print axioms JsProof.JSCert.Source.CallReader.flow_iff
#print axioms JsProof.JSCert.Source.CallReader.executable
#print axioms JsProof.JSCert.Source.CallReader.observed_exact
