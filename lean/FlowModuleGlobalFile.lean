import FlowModuleGlobalCommand
import Test262ModuleGlobalPass

/-!
The realm installs the helper before the graph is linked. The final
state must record a real use of the saved global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleGlobalComposition
open ModuleGlobal (World Host Action Receiver Source)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleGlobal (standard)

def setup (allowed : Bool) : Flow.Linear.Code Unit Host :=
  .read fun _ => fetch (ModuleGlobal.compileThis allowed) fun global =>
    .done ⟨allowed,global⟩

def Installed (allowed : Bool) (h : Host) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (setup allowed) ())
    (Flow.VM.start (.done h) ())

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us last, files = entry :: rest ∧ Installed true standard ∧
    ModuleGlobal.Read.graph files = some us ∧
    ModulePrograms.Evaluated (actions standard) us entry.name last ∧
    0 < last.helpers

theorem installed_iff {allowed : Bool} {h : Host} :
    Installed allowed h ↔ ModuleGlobal.install allowed = some h := by
  rw [Installed,Flow.Linear.trace_iff,setup,effect,ModuleGlobal.install]
  cases ModuleGlobal.compileThis allowed with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some v => constructor <;> intro eq <;> cases eq <;> rfl

theorem disabled (h : Host) : ¬ Installed false h := by
  rw [installed_iff,ModuleGlobal.blocked]
  intro impossible
  cases impossible

variable {files : List Modules.File}

theorem pass_iff : Pass files ↔ ModuleGlobal.Pass files := by
  constructor
  · rintro ⟨entry,rest,us,last,eq,setup,parsed,run,count⟩
    obtain ⟨env,sorted,linked,init,order,once,execution⟩ :=
      (ModulePrograms.evaluated_iff (actions standard)).mp run
    exact ⟨entry,rest,us,env,sorted,last,eq,installed_iff.mp setup,parsed,linked,init,
      order,once,execution,count⟩
  · rintro ⟨entry,rest,us,env,sorted,last,eq,setup,parsed,linked,init,order,once,execution,count⟩
    exact ⟨entry,rest,us,last,eq,installed_iff.mpr setup,parsed,
      (ModulePrograms.evaluated_iff (actions standard)).mpr
        ⟨env,sorted,linked,init,order,once,execution⟩,count⟩

theorem sound (h : ModuleGlobal.check files = true) : Pass files :=
  pass_iff.mpr (ModuleGlobal.sound h)

end JsProof.Test262.ModuleGlobalComposition
