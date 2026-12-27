import Test262ModuleGlobalWorld
import Test262ModuleEffects

/-!
Thread the module environment, global properties and helper count
through the common source-linked evaluation rules.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleGlobal
open ModuleLive

abbrev Units := List Unit

def model (host : Host) : ModuleEffects.Model Unit Action World :=
  ⟨Unit.project, Unit.code, fun start => ⟨start,[],0⟩, step host⟩

abbrev projected := ModuleEffects.projected (model standard)
abbrev actionsFor := ModuleEffects.actionsFor (model standard)
abbrev run (host : Host) := ModuleEffects.run (model host)
abbrev Steps (host : Host) := ModuleEffects.Steps (model host)
abbrev Runs (host : Host) := ModuleEffects.Runs (model host)

end JsProof.Test262.ModuleGlobal
