import FlowModuleNamespaceCommand
import Test262ModuleNamespacePass

/-!
Bind all files, the ordered module trace and a positive observation count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamespaceComposition
open ModuleNamespace (World Item Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

abbrev Evaluated := ModulePrograms.Evaluated actions

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest us last, files = entry :: rest ∧
    ModuleNamespace.Parse.graph files = some us ∧ Evaluated us entry.name last ∧
    0 < last.checks

variable {files : List Modules.File}

theorem pass_iff : Pass files ↔ ModuleNamespace.Pass files :=
  ⟨fun ⟨_,_,_,_,same,read,run,checks⟩ =>
    ⟨_,_,_,_,same,read,(ModulePrograms.evaluated_iff actions).mp run,checks⟩,
   fun ⟨_,_,_,_,same,read,run,checks⟩ =>
    ⟨_,_,_,_,same,read,(ModulePrograms.evaluated_iff actions).mpr run,checks⟩⟩

theorem sound (h : ModuleNamespace.check files = true) : Pass files :=
  pass_iff.mpr (ModuleNamespace.sound h)

theorem count {db : Modules.Table} {owner : String} {s t : World}
    {seq : ModuleNamespace.Sequence} {body : List ModuleNamespace.Iteration}
    (run : Runs machine (command db owner (.forKeys seq body)) s () t) :
    ∃ keys, ModuleNamespace.resolveKeys s owner seq = some keys ∧
      t.locals = s.locals ∧ t.checks = s.checks + keys.length * body.length ∧
      ∀ k ∈ keys, ∀ a ∈ body, ModuleNamespace.compareKey db s owner k a = some true := by
  have step := command_iff.mp run
  rw [ModuleNamespace.step] at step
  obtain ⟨keys,found,done⟩ := Objects.Assign.bind_some_iff.mp step
  exact ⟨keys,found,ModuleNamespace.all_iterations done⟩

end JsProof.Test262.ModuleNamespaceComposition
