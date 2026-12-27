import Test262DynamicOptionAccount
import Test262DynamicOptionBatch

/-!
Both modes share the accepted grammar. Each call rejects before HostLoadImportedModule. The proof includes the actual rejection and Promise.all reaction history. A successful Script alone is insufficient.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault
def check (source : String) := (Read.source false source).any Program.allDone

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ p s js t, Read.source strict source = some p ∧ Accounted p s js t

theorem check_iff (strict : Bool) (source : String) : check source = true ↔ Pass strict source := by
  have grammar : Read.source strict source = Read.source false source := by
    unfold Read.source
    rw [Scan.same strict]
  constructor
  · intro ok
    unfold check at ok
    cases parsed : Read.source false source with
    | none => rw [parsed] at ok; cases ok
    | some p =>
      rw [parsed,Option.any_some] at ok
      obtain ⟨s,js,t,h⟩ := p.allDone_iff.mp ok
      exact ⟨p,s,js,t,grammar.trans parsed,h⟩
  · rintro ⟨p,s,js,t,parsed,h⟩
    rw [check,← grammar,parsed,Option.any_some]
    exact p.allDone_iff.mpr ⟨s,js,t,h⟩

theorem sound {source} (ok : check source = true) : ∀ strict, Pass strict source :=
  fun strict => (check_iff strict source).mp ok

theorem Pass.no_host {strict source} (h : Pass strict source) :
    ∃ p, Read.source strict source = some p ∧
      ∀ left c right, p.calls = left ++ c :: right →
        ∃ fault, Issues c fault := by
  obtain ⟨p,_,_,_,parsed,run⟩ := h
  exact ⟨p,parsed,fun _ _ _ pos => (run.at_input pos).1⟩

end JsProof.Test262.DynamicOption.Fault
