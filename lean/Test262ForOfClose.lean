import Test262ForOfCloseSyntax

/-!
Successful cases reproduce the source assertions and classify
next/result failures separately from control transfers out of the body.
An assertion failure cannot be hidden by the enclosing catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Close
def profile : Profile Plan (Final State) := ⟨read,Plan.eval,Plan.valid⟩

theorem checked {strict source} (ok : Pass profile strict source) :
    ∃ ts p r, LexedWith lexAll strict source ts ∧ read ts = some p ∧
      Execution (engine p) [] 1 .undef p.start r ∧
      p.scope.accepts r.exit.finish = true ∧ p.post ≠ [] ∧
      (∀ x ∈ p.checks r, (Completions.Scalar.num x.actual).datum =
        (Completions.Scalar.num x.probe.expected).datum) ∧
      (∀ e, r.why = .protocol e → r.exit = .raised e ∧
        pull p.producer p.start = (.failed e,r.state)) ∧
      (∀ pending, r.why = .closed pending →
        ∃ x t e u, pull p.producer p.start = (.item x,t) ∧
          doBody p x t = (e,u) ∧ e.continues [] = false ∧ pending = e.fill (some .undef) ∧
          (CleanupFor p.producer).close pending u = (r.exit,r.state)) := by
  obtain ⟨ts,p,r,lexed,parsed,ran,ok⟩ := ok
  obtain ⟨scope,post,all⟩ := accepts_all (p := p) ok
  exact ⟨ts,p,r,lexed,parsed,(prepared (p := p) ran).2,scope,post,all,
    fun _ h => failure_before_body (p := p) ran h,
    fun _ h => closed_after_body (p := p) ran h⟩

theorem body_failed {p r value before}
    (outcome : doBody p value before = r)
    (failed : approved (inspect (beforeBody value before) p.during) = false) :
    r.1 = .raised (.test none) ∧ r.2.loops = before.loops := by
  dsimp only [doBody] at outcome
  rw [failed] at outcome
  cases outcome
  exact ⟨rfl,rfl⟩

theorem body_passed {p r value before}
    (outcome : doBody p value before = r)
    (yes : approved (inspect (beforeBody value before) p.during) = true) :
    r.2.loops = before.loops+1 ∧ r.2.head = some value ∧
      r.2.trace = before.trace ++ [.head value] := by
  dsimp only [doBody] at outcome
  rw [yes] at outcome
  cases outcome
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ForOf.Close
