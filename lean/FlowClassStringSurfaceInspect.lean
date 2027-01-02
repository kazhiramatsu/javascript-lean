import FlowClassStringSurfaceProbe

/-! Prototype membership follows the real chain. Comparing text
    after installing a conversion method uses the changed receiver. -/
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

def inspectPlan (i : ObjectId) : Test → Code Unit
  | .inspect k p => verify i k p
  | .compare k same d => (load i k).bind fun
    | .primitive actual => expectTrue (matchesValue same actual d)
    | _ => .blocked "expected a primitive"
  | .parent => inherited i 34
  | .install k s => (method s).bind (assign i k)
  | .text s => StringCreation.CreationFlow.verify (.object i) (.compareText false true s)

theorem parent_iff {i h t} : Flow.Runs machine (inherited i 34) h () t ↔
    Reach h i 34 ∧ Lineage.isPrototypeOf StringCreation.boxes h
      (.object 34) (.object i) = some (.normal true,h) ∧ t = h := by
  rw [Flow.Linear.Commands.exact_run (inherited_effect ..)]
  constructor
  · intro ok
    obtain ⟨b,path,last⟩ := Assign.bind_some_iff.mp ok
    cases b <;> cases last
    exact ⟨(Lineage.contains_iff path).mp rfl,
      (Lineage.object_test StringCreation.boxes path).1,rfl⟩
  rintro ⟨_,hit,eq⟩
  subst t
  change (Lineage.contains h i 34).bind (fun v => some (Objects.Completion.normal v,h)) =
    some (.normal true,h) at hit
  cases eq : Lineage.contains h i 34 with
  | none => rw [eq] at hit; cases hit
  | some b => rw [eq] at hit; cases b <;> cases hit; rfl

theorem inspect_iff {h i x t} :
    Flow.Runs machine (inspectPlan i x) h () t ↔ Satisfied h i x t := by
  constructor
  · intro ran
    cases x with
    | inspect => exact .inspect (verify_iff.mp ran)
    | compare =>
      obtain ⟨v,u,read,done⟩ := Flow.Runs.bind_iff.mp ran
      cases v with
      | primitive =>
        obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp done
        exact .compare (RegExpMatch.AccessFlow.reads.mp read) yes
      | _ => cases done
    | parent =>
      obtain ⟨path,ok,rfl⟩ := parent_iff.mp ran
      exact .parent path ok
    | install =>
      obtain ⟨v,u,made,wrote⟩ := Flow.Linear.joined.mp ran
      exact .install ((method_effect ..).symm.trans made) (assign_iff.mp wrote)
    | text =>
      obtain ⟨_,cast,yes⟩ := StringCreation.loose_conversion
        ((Flow.Linear.Commands.exact_run (StringCreation.CreationFlow.verify_effect
          (.object i) (.compareText false true _) h)).mp ran)
      exact .text cast yes
  intro ok
  cases ok with
  | inspect proof => exact verify_iff.mpr proof
  | compare read yes =>
    exact .bind (RegExpMatch.AccessFlow.reads.mpr read) ((Confirms.test ..).run.mpr ⟨yes,rfl⟩)
  | parent path ok => exact parent_iff.mpr ⟨path,ok,rfl⟩
  | install made wrote =>
    exact Flow.Linear.joined.mpr ⟨_,_,(method_effect ..).trans made,assign_iff.mpr wrote⟩
  | text cast yes =>
    apply (Flow.Linear.Commands.exact_run (StringCreation.CreationFlow.verify_effect
      (.object i) (.compareText false true _) h)).mpr
    rw [StringCreation.observe,StringCreation.asPrimitive,Conversion.Exotic.run_iff.mpr cast]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [yes]
    rfl

end JsProof.Test262.StringSurface.SurfaceFlow
