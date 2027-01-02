import FlowClassWordReload

/-! The admitted subject fixes the whole post-clone realm, even with a non-callable exec override. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate)
open RegExpIterator (flags)
open RegExpIterator.CloneFlow (test accepted method located select selected observedFlags
  observed prepared prepared_run allocated)
open Strings.Composition (text)
open StringScripts (World getter proto)
open StringScripts.StringFlow (Code V fire fires)
variable {b : Binding} {s : Text} {g : Bool} {r : StringFlags.Realm}

def reload (s : Text) (g : Bool) : Plan Unit :=
  (expectTrue (Strings.allowed s)).bind fun _ =>
  (instantiate s g).bind fun i => expectTrue (decide (i = generatorId))

theorem restored (ok : Reloaded b s g) : Runs machine (reload s g) b.realm () (active b g) :=
  .bind ((Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr (subject_valid ok),rfl⟩)
    (.bind (instantiated ok) ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩))

theorem reload_iff (builtin : Builtin b.handler) :
    Runs machine (reload s g) b.realm () r ↔ Reloaded b s g ∧ r = active b g := by
  refine ⟨fun ran => ?_,fun ⟨ok,eq⟩ => by cases eq;exact restored ok⟩
  obtain ⟨_,_,first,_⟩ := Runs.bind_iff.mp ran
  have ok := reloaded builtin (Strings.allowed_iff.mp ((Confirms.test ..).run.mp first).1) g
  have same := (Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp (restored ok))
  exact ⟨ok,(Prod.mk.inj (Option.some.inj same)).2⟩

end JsProof.Test262.RegExpWord.BindingFlow
