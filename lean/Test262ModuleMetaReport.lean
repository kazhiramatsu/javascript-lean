import Test262LiveReport
import Test262ModuleMetaPass

/-!
Require at least one executed assertion for the public module command.
The syntax-only Test262 cases use Pass independently of this report.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open Values

open ModuleLive

def details (files : List Modules.File) : Option Detail := do
  let first :: _ := files | none
  let us ← Parse.graph files
  let sorted ← plan (ModuleEffects.projected model us) first.name
  let last ← ModuleEffects.complete model us first.name
  if 0 < last.checks then some (sorted.map UnitSource.name,last.checks) else none

def Claim (files : List Modules.File) (observed : Detail) : Prop :=
  Pass files ∧ ∀ first rest us sorted last, files = first :: rest →
    Parse.graph files = some us →
    Orders (ModuleEffects.projected model us) [] [.visit first.name] sorted →
    ModuleEffects.Evaluated model us first.name last →
    (sorted.map UnitSource.name,last.checks) = observed ∧ 0 < last.checks

theorem claim {files observed} (accepted : check files = true)
    (reported : details files = some observed) : Claim files observed := by
  refine ⟨sound accepted,?_⟩
  intro first rest us sorted last structureEq parsed ordered evaluated
  subst files
  unfold details at reported
  obtain ⟨other,readOther,next⟩ := Objects.Assign.bind_some_iff.mp reported
  rw [parsed] at readOther
  cases readOther
  obtain ⟨chosen,planned,rest⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨final,completed,shown⟩ := Objects.Assign.bind_some_iff.mp rest
  rw [ordered.unique (plan_ok planned).1,
      ModuleEffects.Evaluated.unique model evaluated (ModuleEffects.complete_sound model completed)]
  change (if 0 < final.checks then some (chosen.map UnitSource.name,final.checks) else none) =
    some observed at shown
  split at shown
  · exact ⟨Option.some.inj shown,by assumption⟩
  · cases shown

theorem Claim.executed {files observed} (h : Claim files observed) :
    ∃ us start sorted last,
      Parse.graph files = some us ∧
      instantiate (database (ModuleEffects.projected model us)) (ModuleEffects.projected model us) = some start ∧
      ModuleEffects.Runs model us (database (ModuleEffects.projected model us)) (model.start start) sorted last ∧
      (sorted.map UnitSource.name,last.checks) = observed ∧
      exactOrder (ModuleEffects.projected model us) sorted = true ∧ 0 < last.checks := by
  obtain ⟨first,rest,us,last,entry,parsed,_,evaluated⟩ := h.1
  obtain ⟨start,sorted,link,init,order,exactly,ran⟩ := evaluated
  have seen := h.2 first rest us sorted last entry parsed order
    ⟨start,sorted,link,init,order,exactly,ran⟩
  exact ⟨us,start,sorted,last,parsed,init,ran,seen.1,exactly,seen.2⟩

end JsProof.Test262.ModuleMeta
