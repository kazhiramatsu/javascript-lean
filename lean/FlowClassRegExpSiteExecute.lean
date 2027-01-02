import FlowClassRegExpSiteDispatch

/-! Perform the lookup on the captured site. An overridden method is
    called with the original base. Only the call may change the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open StringFlags.FlagFlow (constructorTable constructor_models supplied supplied_models)
open AccessFlow (path path_effect resolves assign assign_effect)
open RegExpMatchAll (Matcher)
open Values (Text)
variable {A : Type} {call : Handler A} {eval : Callback A}

def execute (s : Site A) (call : Handler A) (eval : Callback A) (arg : V) :=
  (path s.lookup).bind fun _ =>
    Flow.MatchAllSchedule.run (methods s call) fire (s.ops eval) (.object s.base) arg

theorem execute_iff (ok : Handles call eval) {s arg out t} :
    Runs machine (execute s call eval arg) s.realm.heap out t ↔ s.Executed eval arg (out,t) := by
  rw [execute,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,seen,ran⟩
    obtain ⟨yes,rfl⟩ := (path_effect ..).run.mp seen
    exact ⟨resolves.mp yes,(Flow.MatchAllSchedule.applied (models ok s) fires).mp ran⟩
  rintro ⟨seen,applied⟩
  exact ⟨_,_,(path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩,
    (Flow.MatchAllSchedule.applied (models ok s) fires).mpr applied⟩

end JsProof.Test262.RegExpMatch.SpeciesFlow
