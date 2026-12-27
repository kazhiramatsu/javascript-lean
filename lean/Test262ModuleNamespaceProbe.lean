import Test262ModuleCheck
import Test262ModuleNamespacePass

/-!
Paired observations of a final namespace assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

def lastResult (db : Modules.Table) (owner : String) (s : World) : Action → Option Bool
  | .observe a => verdict db s owner a
  | .construct x (some e) => do
    let (out,_) ← construct db s owner x
    return matchesExpected (some e) out
  | _ => none

abbrev trace := ModuleEffects.trace model Parse.graph lastResult
abbrev probe := ModuleEffects.probe model Parse.graph lastResult check

theorem agrees {files b} (h : probe files = some b) :
    trace files = some b ∧ check files = b :=
  ModuleEffects.agrees model Parse.graph lastResult check h

end JsProof.Test262.ModuleNamespace
