import FlowClassStringFlagsFile
import FlowClassStringHookCapture
import Test262StringMatcher

/-! Use the literal flags accessors with a user hook. The hook records
    its own receiver and actual arguments before returning the sentinel. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMatcher.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open StringFlags (Scope Realm prototype)
open StringFlags.FlagFlow (handler handles lookup_iff probe probe_iff allocation)
open RegExpContext.ContextFlow (Plan heapCell allocate)

def invoke (fn self : V) (args : List V) : OutcomeCode V :=
  if fn = closure then
    (StringHook.HookFlow.capture self args).bind fun _ => .done (.normal result)
  else .blocked "unknown @@matchAll or @@replace method"

theorem invoked (fn self args) :
    Flow.Effect.Implements machine (invoke fn self args) (fun h => call h fn self args) := by
  intro h out t
  rw [Flow.Linear.runs_iff,invoke]
  dsimp only
  rw [call]
  by_cases eq : fn = closure
  · rw [ite_eq_left eq,ite_eq_left eq]
    rfl
  rw [ite_eq_right eq,ite_eq_right eq]
  rfl

def table (sc : Scope) : Flow.StringProtocol.Methods State :=
  ⟨⟨⟨StringFlags.FlagFlow.lookup sc,fun h f => decide (f = closure) || StringFlags.callable h f,invoke⟩,
    probe sc⟩,fun _ _ => .blocked "out of scope primitive method"⟩

theorem models (sc) : Flow.StringProtocol.Models (table sc) (ops sc) :=
  ⟨⟨⟨lookup_iff sc,fun _ _ => rfl,invoked⟩,probe_iff sc⟩,
    fun _ _ => Flow.Effect.Implements.blocked _⟩

end JsProof.Test262.StringMatcher.MatcherFlow
