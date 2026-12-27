import Test262ModuleGlobalRead
import Test262ModuleGlobalRun

/-!
The checked theorem includes source bytes, all module records, linking and evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open ModuleLive

abbrev complete (host : Host) := ModuleEffects.complete (model host)

def replay (permitted : Bool) (files : List Modules.File) : Option World := do
  let entry::_ := files | none
  let h ← install permitted
  let us ← Read.graph files
  complete h us entry.name

-- The helper must actually be read. Graphs with no helper observation
-- are outside this profile even when they are valid ModuleLive inputs.
def check (files : List Modules.File) : Bool :=
  match replay true files with
  | some last => decide (0 < last.helpers)
  | none => false

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us start sorted last, files = entry :: rest ∧
    install true = some standard ∧
    Read.graph files = some us ∧
    Modules.Links (database (projected us)) entry.name .ready ∧
    instantiate (database (projected us)) (projected us) = some start ∧
    Orders (projected us) [] [.visit entry.name] sorted ∧
    exactOrder (projected us) sorted = true ∧
    Runs standard us (database (projected us)) ⟨start,[],0⟩ sorted last ∧
    0 < last.helpers

theorem disabled (files : List Modules.File) : replay false files = none := by
  cases files <;> rfl

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases files with
  | nil => cases ok
  | cons entry rest =>
    cases result : replay true (entry::rest) with
    | none => rw [result] at ok; cases ok
    | some last =>
      rw [result] at ok
      change decide (0 < last.helpers) = true at ok
      unfold replay at result
      rw [supplied] at result
      change (Read.graph (entry::rest) >>= _) = _ at result
      obtain ⟨us,parsed,completed⟩ := Objects.Assign.bind_some_iff.mp result
      obtain ⟨start,sorted,linked,initialized,order,exactly,ran⟩ :=
        ModuleEffects.complete_sound (model standard) completed
      exact ⟨entry,rest,us,start,sorted,last,rfl,supplied,parsed,linked,
        initialized,order,exactly,ran,of_decide_eq_true ok⟩

end JsProof.Test262.ModuleGlobal
