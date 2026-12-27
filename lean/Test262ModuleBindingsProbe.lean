import Test262ModuleBindings
import Test262ModuleCheck
import Test262LiveProbe

/-!
A wrong control must reach its own last assertion with complete
operands. A failed read, link or earlier assertion gives no result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

def inspect (db : Modules.Table) (m : String) (s : World) : Action → Option Bool
  | .read x i d => do
    let xs ← s.array ⟨m,x⟩
    return Harness.same (← select xs i) d
  | .core cmd => do
    if let .throws expected (.read (.name x)) := cmd then
      if s.missing ⟨m,x⟩ then return expected == .reference
    guard (s.observes m cmd)
    ModuleLive.compare db m s.env cmd
  | _ => none

abbrev trace := ModuleEffects.trace model Read.graph inspect
abbrev probe := ModuleEffects.probe model Read.graph inspect check

theorem agrees {files b} (ok : probe files = some b) :
    trace files = some b ∧ check files = b :=
  ModuleEffects.agrees model Read.graph inspect check ok

end JsProof.Test262.ModuleBindings
