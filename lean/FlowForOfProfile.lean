import FlowAnnexEvalCells
import FlowLinearQueryChecks
import Test262ForOfScript

/-!
A source profile supplies separate programs for evaluation and
observation. The first program returns the complete result before
the second program reads it. The old verdict appears only in the proof
of equivalence and in certificates for closed source files.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Tokens lexAll)
variable {A B : Type}


structure Profile (A B : Type) where
  old : ForOf.Profile A B
  evaluate : A → Query.Op B
  observe : A → B → Query.Op Unit
  evaluated : ∀ p r, Trace (evaluate p) () r () ↔ old.eval p = some r
  observed : ∀ p r, Trace (observe p r) () () () ↔ old.accept p r = true

variable {d : Profile A B} {p : A} {strict : Bool} {source : String}

def Profile.script (d : Profile A B) (p : A) :=
  (d.evaluate p).bind (d.observe p)

theorem observations :
    Trace (d.script p) () () () ↔
      ∃ r, Trace (d.evaluate p) () r () ∧ Trace (d.observe p r) () () () := by
  rw [Profile.script,bind_iff]
  exact ⟨fun ⟨r,⟨⟩,a,b⟩ => ⟨r,a,b⟩,fun ⟨r,a,b⟩ => ⟨r,(),a,b⟩⟩

theorem check_iff :
    d.old.check p = true ↔ Trace (d.script p) () () () := by
  rw [ForOf.verdict,observations]
  exact exists_congr fun r =>
    and_congr (d.evaluated p r).symm (d.observed p r).symm

def Pass (d : Profile A B) (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ d.old.read ts = some p ∧ Trace (d.script p) () () ()

theorem pass_iff : Pass d strict source ↔ ForOf.Pass d.old strict source := by
  constructor
  · rintro ⟨ts,p,lexed,read,ok⟩
    obtain ⟨r,early,late⟩ := observations.mp ok
    exact ⟨ts,p,r,lexed,read,(d.evaluated p r).mp early,(d.observed p r).mp late⟩
  · rintro ⟨ts,p,r,lexed,read,early,late⟩
    exact ⟨ts,p,lexed,read,observations.mpr ⟨r,(d.evaluated p r).mpr early,
      (d.observed p r).mpr late⟩⟩

theorem pass_both {raw header body : String} {ts : Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : d.old.read ts = some p)
    (ok : d.old.check p = true) (strict : Bool) : Pass d strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_iff.mp ok⟩

theorem Pass.replay (ok : Pass d strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ d.old.read ts = some p ∧ d.old.check p = true :=
  ForOf.Pass.replay (pass_iff.mp ok)

end JsProof.Test262.ForOfComposition
