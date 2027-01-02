import FlowClassRegExpSiteInstall
import Test262RegExpMatchPattern

/-! Materialize the literal before installing dynamic constructor properties. A successful setup returns its own realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open RegExpMatchAll (Result)
open StringFlags (Realm)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
variable {A : Type} {s : Site A} {r : Realm} {h t : World}
  {call : Handler A} {eval : Callback A} {v : V}

def startWith (x : Literal) (k : Plan (Site A)) : Plan (Site A) :=
  (allocate x.flags).bind fun _ => k

def SetsUp (make : Plan (Site A)) (choice : Option (Site A)) :=
  ∀ {s r}, Runs machine make initial s r ↔ choice = some s ∧ r = s.realm

theorem start_with {x : Literal} {k : Plan (Site A)} {choice}
    (ok : effect k x.realm = choice.map snapshot) : SetsUp (startWith x k) choice := by
  intro s r
  have hit : effect (startWith x k) initial = choice.map snapshot := by
    rw [startWith,sequence,allocate_effect,Option.bind_eq_bind,Option.bind_some]
    exact ok
  rw [Flow.Linear.runs_iff,hit]
  constructor
  · intro eq
    obtain ⟨u,ready,e⟩ := Assign.map_some eq
    cases e
    exact ⟨ready,rfl⟩
  rintro ⟨made,rfl⟩
  rw [made]
  rfl

theorem direct (x : Literal) (body : A) :
    SetsUp (startWith x (register x.pattern body)) (withFunction x.pattern x.realm body) :=
  start_with (register_effect ..)

end JsProof.Test262.RegExpMatch.SpeciesFlow
