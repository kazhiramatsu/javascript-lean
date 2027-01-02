import FlowClassStringSurfaceInspect

/-! A property test receives the latest holder. An explicit save
    copies its current reference, then identity re-resolves the holder. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface.SurfaceFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringLocked.LockedFlow (data data_iff probe probe_iff delete_modes)
open StringLocked (Locked)
open StringMutation.MutationFlow (resolve resolve_effect requireObject object_iff inherited
  inherited_effect assign assign_iff)
open StringRaw.RawFlow (store store_iff)
open RegExpMatch.AccessFlow (load)
open Values (Text)

def row : Action → Code Unit
  | .build name a => (StringCreation.CreationFlow.call ⟨true,a⟩).bind fun
    | .normal v => store name v
    | _ => .blocked "failed String construction"
  | .save name => (resolve .prototype).bind (store name)
  | .identity name => (requireObject .prototype).bind fun i => .read fun t =>
      expectTrue (decide (t.extra.read name = some (.object i)))
  | .add k d => assign 34 k (.primitive d)
  | .test base x => (requireObject base).bind fun i => inspectPlan i x

theorem row_iff {h a t} : Flow.Runs machine (row a) h () t ↔ Step h a t := by
  constructor
  · intro ran
    cases a with
    | build =>
      obtain ⟨v,u,get,save⟩ := Flow.Runs.bind_iff.mp ran
      cases v with
      | normal =>
        cases store_iff.mp save
        exact .build (StringCreation.CreationFlow.call_iff.mp get)
      | _ => cases save
    | save =>
      obtain ⟨_,_,get,save⟩ := Flow.Linear.joined.mp ran
      cases store_iff.mp save
      exact .save ((resolve_effect ..).symm.trans get)
    | identity =>
      obtain ⟨_,_,base,check⟩ := Flow.Runs.bind_iff.mp ran
      rw [Flow.Runs.read_iff] at check
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp check
      exact .identity (object_iff.mp base) (of_decide_eq_true yes)
    | add => exact .add (assign_iff.mp ran)
    | test =>
      obtain ⟨_,_,base,yes⟩ := Flow.Runs.bind_iff.mp ran
      exact .test (object_iff.mp base) (inspect_iff.mp yes)
  intro ok
  cases ok with
  | build made => exact .bind (StringCreation.CreationFlow.call_iff.mpr made) (store_iff.mpr rfl)
  | save get => exact Flow.Linear.joined.mpr ⟨_,_,(resolve_effect ..).trans get,store_iff.mpr rfl⟩
  | identity base yes =>
    exact .bind (object_iff.mpr base)
      (Flow.Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true yes,rfl⟩))
  | add wrote => exact assign_iff.mpr wrote
  | test base observed => exact .bind (object_iff.mpr base) (inspect_iff.mpr observed)

end JsProof.Test262.StringSurface.SurfaceFlow
