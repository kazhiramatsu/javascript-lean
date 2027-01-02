import FlowClassStringPatternCallbackBody

/-! Only calls to the allocated function enter the script. The
    original matcher, its flag getters, and unrelated methods keep
    their exact semantics. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringPatternReplace (text)
open StringPatternTemplate.TemplateFlow (plus plus_iff)
open Values (Text)

open StringPattern.PatternFlow (matcher matcher_models)
open RegExpProtocol (Instance)

def lookupCall (r : Instance) (d : Declaration) (f self : V) (xs : List V) : OutcomeCode V :=
  if f = .object fn then .read fun h =>
    if h.node fn = some (node d) then call d.body self xs
    else .blocked "lost callback"
  else (matcher r).conversion.call f self xs

theorem call_iff (r d f self xs) : Flow.Effect.Implements machine
    (lookupCall r d f self xs)
    (fun h => (library r d).exec.strings.conversion.call h f self xs) := by
  intro h out t
  dsimp only [lookupCall]
  by_cases same : f = .object fn
  · rw [ite_eq_left same, Flow.Linear.runs_iff,effect]
    subst f
    dsimp only [library,extend]
    rw [ite_eq_left rfl]
    by_cases held : h.node fn = some (node d)
    · rw [ite_eq_left held,ite_eq_left held,call_effect]
    rw [ite_eq_right held,ite_eq_right held]
    rfl
  rw [ite_eq_right same,library,(fallback _ d h same).2]
  exact (matcher_models r).conversion.call f self xs

def table (r : Instance) (d : Declaration) :=
  { matcher r with
    conversion.callable := (library r d).exec.strings.conversion.callable
    conversion.call := lookupCall r d }

theorem models (r d) : Flow.PatternProtocol.Models machine (table r d) (library r d).exec :=
  ⟨⟨(matcher_models r).conversion.get,fun _ _ => rfl,call_iff r d⟩,
    (matcher_models r).getter,(matcher_models r).builtin⟩

end JsProof.Test262.StringPatternCallback.CallbackFlow
