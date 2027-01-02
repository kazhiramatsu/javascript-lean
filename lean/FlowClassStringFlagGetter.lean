import FlowClassStringCall
import Test262StringFlagsLookup

/-! Flag getter dispatch includes the builtin brand read, overrides with
    a counter, fixed values, captured values and the fallback throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (effect_of_implements)
open StringScripts (State)
open StringScripts.StringFlow (OutcomeCode raise)

def response (scope : Scope) : Getter → OutcomeCode V
  | .error => raise
  | .fixed d => .done (.normal (.primitive d))
  | .counted d => .read fun h => .write (tick h) (.done (.normal (.primitive d)))
  | .captured => .read fun h => .write (tick h) (.done (.normal (.primitive scope.captured)))

theorem response_effect (scope h g) :
    effect (response scope g) h = some (respond scope h g) := by
  cases g <;> rfl

def handler (scope : Scope) : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun id recv _ =>
  match builtin id with
  | some f => .done (RegExpFlags.has prototype (original scope) f recv)
  | none =>
    match scope.callbacks.find? (fun p => p.1 == id) with
    | some (_,body) => response scope body
    | none => fire id recv []

theorem handles (scope) : Flow.OrdinaryAccess.Dispatches machine (handler scope) (getter scope) := by
  intro id recv args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [handler,getter]
  cases builtin id
  · cases scope.callbacks.find? (fun p => p.1 == id) with
    | none => exact (Flow.Linear.runs_iff.symm.trans (fires id recv []))
    | some pair =>
      cases pair
      dsimp only
      rw [response_effect]
  rfl

end JsProof.Test262.StringFlags.FlagFlow
