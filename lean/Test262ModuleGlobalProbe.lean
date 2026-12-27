import Test262ModuleCheck
import Test262ModuleGlobalPass
import Test262LiveProbe

/-!
Paired module controls with explicit mismatches.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open ModuleLive

-- A false result is a reached and completed assertion with unequal
-- operands. A failed parse, an unavailable host or a link failure yields
-- no result. The optional check on a final descriptor is handled here.
def lastResult (db : Modules.Table) (owner : String) (s : World) : Action → Option Bool
  | .core cmd => do
    guard (s.helpers > 0)
    ModuleLive.compare db owner s.locals cmd
  | .test base key how => do
    let next ← access standard owner s base
    guard (next.helpers > 0 && allowedCheck key how)
    match how with
    | .same _ | .absent => observe next.props key how
    | _ => none
  | _ => none

abbrev trace := ModuleEffects.trace (model standard) Read.graph lastResult
abbrev probe := ModuleEffects.probe (model standard) Read.graph lastResult check

theorem agrees {files b} (h : probe files = some b) :
    trace files = some b ∧ check files = b :=
  ModuleEffects.agrees (model standard) Read.graph lastResult check h

end JsProof.Test262.ModuleGlobal
