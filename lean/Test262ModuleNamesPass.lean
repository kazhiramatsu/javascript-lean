import Test262ModuleNamesRead
import Test262ModuleNamesWorld
import Test262ModuleCheck

/-!
Bindings, dependency order and at least one successfully completed assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open Values

open ModuleLive

def replay (files : List Modules.File) : Option World := do
  let entry::_ := files | none
  let us ← Parse.graph files
  ModuleEffects.complete model us entry.name

def check (files : List Modules.File) : Bool :=
  match replay files with
  | some final => decide (0 < final.checks)
  | none => false

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us last, files = entry :: rest ∧ Parse.graph files = some us ∧
    ModuleEffects.Evaluated model us entry.name last ∧ 0 < last.checks

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases files with
  | nil => cases ok
  | cons entry rest =>
    cases result : replay (entry::rest) with
    | none => rw [result] at ok; cases ok
    | some last =>
      rw [result] at ok
      change decide (0 < last.checks) = true at ok
      unfold replay at result
      change (Parse.graph (entry::rest) >>= _) = _ at result
      obtain ⟨us,parsed,completed⟩ := Objects.Assign.bind_some_iff.mp result
      exact ⟨entry,rest,us,last,rfl,parsed,ModuleEffects.complete_sound model completed,
        of_decide_eq_true ok⟩

def lastResult (db : Modules.Table) (owner : String) (s : World) : Action → Option Bool
  | .observe a => test db owner s a
  | _ => none

abbrev trace := ModuleEffects.trace model Parse.graph lastResult
abbrev probe := ModuleEffects.probe model Parse.graph lastResult check

theorem agrees {files b} (h : probe files = some b) :
    trace files = some b ∧ check files = b :=
  ModuleEffects.agrees model Parse.graph lastResult check h

end JsProof.Test262.ModuleNames
