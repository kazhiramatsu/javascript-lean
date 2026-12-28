import Test262ChainAwaitDispatchRules

/-!
Optional chaining across Await uses the same FIFO delivery spec as
other native clients. A proof retains the distinction between passing
a fulfilled undefined and calling the completion hook without arguments.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.ChainAwait
open Async (Outcome unitResult)

def rules (p : Program) : PromiseSpec.Client Tag Data where
  start := Initial p
  react := Reaction
  accept := p.post

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) := by
  refine ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,?_⟩
  intro s
  exact decide_eq_true_iff

def Interpreted (helper caller : Bool) (src : String) :=
  ∃ ts p jobs, LexedWith lex caller src ts ∧ parse helper ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs ∧ jobs.map mark = p.phases

theorem interpreted_iff {helper caller src} :
    Interpreted helper caller src ↔ Pass helper caller src := by
  constructor
  · rintro ⟨ts,p,jobs,tokens,parsed,accepted,_⟩
    exact ⟨ts,p,tokens,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,tokens,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    obtain ⟨_,_,e⟩ := ok.execution (implements p)
    exact ⟨ts,p,jobs,tokens,parsed,ok,(trace e).2.2.2.1⟩

end JsProof.Test262.ChainAwait
