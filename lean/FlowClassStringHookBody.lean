import FlowClassStringHookCapture
import FlowClassStringProtocolRun
import FlowClassStringProbe

/-! Protocol dispatch tests callability and preserves the original
    receiver. Throwing bodies allocate an error without returning a sentinel. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHook.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode allocate get fire fires)
open RegExpMatch (Lookup)
open RegExpMatch.AccessFlow (checked check_effect)

def invoke (mode : Body) (fn self : V) (args : List V) : OutcomeCode V :=
  if fn = closure then
    match mode with
    | .record _ => (capture self args).bind fun _ => .done (.normal sentinel)
    | .throwing => StringScripts.StringFlow.raise
    | .getter => .blocked "accessor has no method body"
  else .blocked "unknown hook"

theorem invoked (mode fn self args) :
    Flow.Effect.Implements machine (invoke mode fn self args) (fun h => call mode h fn self args) := by
  intro h out t
  rw [Flow.Linear.runs_iff,invoke.eq_def]
  dsimp only
  rw [call.eq_def]
  by_cases eq : fn = closure
  · rw [ite_eq_left eq,ite_eq_left eq]
    cases mode <;> rfl
  rw [ite_eq_right eq,ite_eq_right eq]
  rfl

def table (b : Body) : Flow.StringProtocol.Methods State :=
  ⟨⟨⟨get,callable,invoke b⟩,StringScripts.StringFlow.plain.regexp⟩,
    fun _ _ => .blocked "primitive lookup outside hook realm"⟩

theorem models (b) : Flow.StringProtocol.Models (table b) (ops b) :=
  ⟨⟨⟨StringScripts.StringFlow.models.get,fun _ _ => rfl,invoked b⟩,
    StringScripts.StringFlow.plain_models.probe⟩,fun _ _ => Flow.Effect.Implements.blocked _⟩

def Execute (version : Strings.Protocol.Edition) (p : Program) (h : World)
    (answer : Strings.Protocol.Result State) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.StringProtocol.run version (table p.body) (ops p.body) p.input) h)
    (Flow.VM.start (.done answer.1) answer.2)

theorem execute_iff {version p h answer} : Execute version p h answer ↔
    Strings.Protocol.Executed version (ops p.body) p.input h answer :=
  Flow.VM.execution_iff.trans (Flow.StringProtocol.executed (models p.body))

theorem getter_exit (p : Program) (mode : p.body = .getter) {h}
    (ready : Ready p h) (version : Strings.Protocol.Edition) :
    Execute version p h (error h) ∧
    Runs machine (get 23 (property p.method)) h
      (.throwValue (.object h.nodes.length)) (error h).2 := by
  have first := dispatched ready version
  have second := lookup ready.2.1
  have eq : outcome p h = error h := by rw [outcome,mode]
  rw [eq] at first
  rw [mode] at second
  exact ⟨execute_iff.mpr first,(Flow.OrdinaryAccess.get_iff fires ..).mpr (get_iff.mp second)⟩

end JsProof.Test262.StringHook.HookFlow
