import Test262Reflexivity
import Test262ModuleImportCatch

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleImportCatch.Control

def source (body : String) : List Modules.File :=
  [⟨"./case.mjs","try { await import('service-name'); } catch (e) {" ++ body ++ "}"⟩]

theorem silent : Pass (source "") := sound (by kernel_rfl)
theorem no_swallow : check (source "throw e;") = false := by kernel_rfl
theorem bare : check [⟨"./case.js","await import('service-name');"⟩] = false := by kernel_rfl
theorem spare : check (source "" ++ source "") = false := by kernel_rfl
theorem caught (v : Async.Value) (late : Bool) : completes late (.rejected v) := both late _ rfl
theorem imported (id : Nat) (late : Bool) : completes late (.fulfilled (.object id)) := both late _ rfl

end JsProof.Test262.ModuleImportCatch.Control

#print axioms JsProof.Test262.ModuleImportCatch.both
#print axioms JsProof.Test262.ModuleImportCatch.sound
#print axioms JsProof.Test262.ModuleImportCatch.Control.silent
#print axioms JsProof.Test262.ModuleImportCatch.Control.no_swallow
#print axioms JsProof.Test262.ModuleImportCatch.Control.bare
#print axioms JsProof.Test262.ModuleImportCatch.Control.spare
#print axioms JsProof.Test262.ModuleImportCatch.Control.caught
#print axioms JsProof.Test262.ModuleImportCatch.Control.imported
