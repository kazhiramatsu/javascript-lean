import Test262ModuleMetaRead
import Test262ModuleMetaEval
import Test262ModuleCheck

/-!
Establish full parsing, relevance, linking and completion for the default host.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open Values

namespace Parse
theorem full_source {file u} (ok : unit file = some u) :
    u.name = file.name ∧ ModuleMeta.admissible u = true ∧
    ∃ ts, ModuleNamespace.Scan.Scanned true (bytes file.source) ts ∧ actions ts.length ts = some u.code := by
  unfold unit at ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨ts,tokens,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨code,read,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,checks,result⟩ := Objects.Assign.bind_some_iff.mp ok
  cases result
  have valid : ModuleMeta.admissible ⟨file.name,code⟩ = true := by
    cases h : ModuleMeta.admissible ⟨file.name,code⟩ with
    | true => rfl
    | false =>
      change (guard (ModuleMeta.admissible ⟨file.name,code⟩ = true) : Option _) = _ at checks
      rw [h] at checks
      cases checks
  exact ⟨rfl,valid,ts,ModuleNamespace.Scan.sound tokens,read⟩
end Parse

-- The syntax-only cases deliberately contain no observation. Require
-- actual import.meta syntax or a checked eval of the meta property.
def termUses : Term → Bool
  | .literal .. | .variable .. | .call .. => false
  | _ => true

def effectUses : Effect → Bool
  | .assign _ none => false
  | .assign _ (some t) | .evaluate t => termUses t
  | .observe (.equal _ a b) => termUses a || termUses b
  | .mutate .. | .observe (.throws ..) => true

def mentions : Action → Bool
  | .link _ => false
  | .perform op => effectUses op
  | .function .. | .whenExtensible .. => true

def relevant (us : List Program) := us.any fun u => u.code.any mentions

def replay (files : List Modules.File) : Option World := do
  let entry::_ := files | none
  let us ← Parse.graph files
  guard (relevant us)
  ModuleEffects.complete model us entry.name

def check (files : List Modules.File) : Bool := (replay files).isSome

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us last, files = entry :: rest ∧ Parse.graph files = some us ∧
    relevant us = true ∧ ModuleEffects.Evaluated model us entry.name last

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases files with
  | nil => cases ok
  | cons entry rest =>
    cases result : replay (entry::rest) with
    | none => rw [result] at ok; cases ok
    | some last =>
      unfold replay at result
      change (Parse.graph (entry::rest) >>= _) = _ at result
      obtain ⟨us,parsed,body⟩ := Objects.Assign.bind_some_iff.mp result
      obtain ⟨_,used,completed⟩ := Objects.Assign.bind_some_iff.mp body
      have shows : relevant us = true := by
        cases h : relevant us with
        | true => rfl
        | false =>
          change (guard (relevant us = true) : Option _) = _ at used
          rw [h] at used
          cases used
      exact ⟨entry,rest,us,last,rfl,parsed,shows,ModuleEffects.complete_sound model completed⟩

def lastResult (_ : Modules.Table) (owner : String) (s : World) : Action → Option Bool
  | .perform (.observe a) => do return (← test s owner a).1
  | _ => none

abbrev trace := ModuleEffects.trace model Parse.graph lastResult
abbrev probe := ModuleEffects.probe model Parse.graph lastResult check

theorem agrees {files b} (h : probe files = some b) :
    trace files = some b ∧ check files = b :=
  ModuleEffects.agrees model Parse.graph lastResult check h

end JsProof.Test262.ModuleMeta
