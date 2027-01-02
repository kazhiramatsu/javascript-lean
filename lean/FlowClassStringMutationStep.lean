import FlowClassStringMutationEdit
import FlowClassStringMutationInspect

/-! A successful construction validates the saved constructor
    identity and leaves the fresh wrapper available in the caller's state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation.MutationFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allowed allow given found)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open RegExpMatch.AccessFlow (load load_effect)
open StringCreation.CreationFlow (verify verify_effect)
open PrimitiveHome (key)
open StringCalls (remember)

open StringRaw.RawFlow (store store_iff)

def create (base : Source) (d : Values.Datum) : Code V :=
  (resolve base).bind fun fn =>
    (expectTrue (decide (fn = .object 35))).bind fun _ =>
    (Flow.UnicodeSchedule.createString fire StringCalls.ArgumentFlow.methods StringCreation.realm
      true (.supplied (.primitive d) none)).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt construction"

theorem create_iff {base d h v u} :
    Flow.Runs machine (create base d) h v u ↔ Constructed h base d v u := by
  rw [create,Flow.Linear.joined]
  constructor
  · rintro ⟨fn,t,get,rest⟩
    obtain ⟨_,_,same,build⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp same
    cases of_decide_eq_true ok
    obtain ⟨reply,_,made,done⟩ := Flow.Runs.bind_iff.mp build
    cases reply <;> cases done
    exact ⟨_,(resolve_effect ..).symm.trans get,
      (Flow.UnicodeSchedule.creation_iff (r := StringCreation.realm) fires
        StringCalls.ArgumentFlow.models).mp made⟩
  rintro ⟨t,ref,made⟩
  exact ⟨.object 35,t,(resolve_effect ..).trans ref,
    .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
      (.bind ((Flow.UnicodeSchedule.creation_iff (r := StringCreation.realm) fires
        StringCalls.ArgumentFlow.models).mpr made) .done)⟩

def row : Action → Code Unit
  | .alias n => capture.bind (store n)
  | .construct n b d => (create b d).bind (store n)
  | .literal n s => store n (.primitive (.text s))
  | .write b k v => put b k v
  | .remove => erase
  | .test base q => (resolve base).bind fun v => inspect v q

theorem row_iff {a h t} : Flow.Runs machine (row a) h () t ↔ Step h a t := by
  constructor
  · intro ran
    cases a with
    | alias =>
      obtain ⟨v,u,made,saved⟩ := Flow.Linear.joined.mp ran
      cases store_iff.mp saved
      exact .alias ((capture_effect ..).symm.trans made)
    | construct =>
      obtain ⟨v,u,made,saved⟩ := Flow.Runs.bind_iff.mp ran
      cases store_iff.mp saved
      exact .construct (create_iff.mp made)
    | literal => cases store_iff.mp ran; exact .literal
    | write => exact .write (put_iff.mp ran)
    | remove => exact .remove (erase_iff.mp ran)
    | test =>
      obtain ⟨v,u,get,yes⟩ := Flow.Linear.joined.mp ran
      exact .test ((resolve_effect ..).symm.trans get)
        ((Flow.Linear.Commands.exact_run (inspect_effect ..)).mp yes)
  intro step
  cases step with
  | alias made =>
    exact Flow.Linear.joined.mpr ⟨_,_,(capture_effect ..).trans made,store_iff.mpr rfl⟩
  | construct made => exact .bind (create_iff.mpr made) (store_iff.mpr rfl)
  | literal => exact store_iff.mpr rfl
  | write wrote => exact put_iff.mpr wrote
  | remove deleted => exact erase_iff.mpr deleted
  | test get yes => exact Flow.Linear.joined.mpr ⟨_,_,(resolve_effect ..).trans get,
      (Flow.Linear.Commands.exact_run (inspect_effect ..)).mpr yes⟩

end JsProof.Test262.StringMutation.MutationFlow
