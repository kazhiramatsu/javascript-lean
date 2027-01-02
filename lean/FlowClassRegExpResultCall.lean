import FlowClassRegExpResultSetup

/-! Resolve the saved exec function by identity. A registered poison getter allocates the error in the calling heap. Delegate every other action to the shared matcher protocol. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpResult.ResultFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe observe_iff)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)

open Flow.PatternProtocol (Methods Models)

def dispatch (c : Context) (v self : V) (args : List V) : OutcomeCode V :=
  if v = .object c.fn then .done (.normal (.object c.result))
  else (matcher (some c.source) c.methods).conversion.call v self args

def read (c : Context) : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun i self args =>
  if c.poisons.contains i then raise else (matcher (some c.source) c.methods).getter i self args

def engine (c : Context) : Methods State Empty Empty :=
  let lib := matcher (some c.source) c.methods
  {lib with
    getter := read c
    conversion.callable := fun h v => decide (v = .object c.fn) || lib.conversion.callable h v
    conversion.call := dispatch c}

theorem models (c : Context) : Models machine (engine c) (ops c).exec := by
  have lib := matcher_models (some c.source) c.methods
  refine ⟨⟨lib.conversion.get,?_,?_⟩,?_,lib.builtin⟩
  · intro h v
    dsimp only [engine,ops,base]
    rw [lib.conversion.callable]
  · intro v self args h out t
    dsimp only [engine,dispatch,ops,base]
    by_cases eq : v = .object c.fn
    · rw [ite_eq_left eq,ite_eq_left eq]
      exact Flow.Effect.Implements.done _
    rw [ite_eq_right eq,ite_eq_right eq]
    exact lib.conversion.call v self args
  intro i self args h out t
  dsimp only [engine,read,ops,getter,base]
  cases c.poisons.contains i with
  | false => exact lib.getter i self args
  | true => rw [Flow.Linear.runs_iff]; rfl

def replace (c : Context) (p : Probe) : OutcomeCode V :=
  Flow.ReplacementSchedule.replace (engine c) fire (ops c) box RegExpSubstitution.budget
    (.object c.rx) (text p.subject) (text p.template)

theorem replace_iff {c p h result t} :
    Runs machine (replace c p) h result t ↔
    RegExpReplace.Executed (ops c) (renderer c) h (.object c.rx)
      (text p.subject) (text p.template) (result,t) :=
  Flow.ReplacementSchedule.executed (lib := ops c) (models c) fires

end JsProof.Test262.RegExpResult.ResultFlow
