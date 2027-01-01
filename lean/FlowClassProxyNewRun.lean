import FlowClassProxyNewCheck

/-! Preserve the ordered log across declaration, invocation, assertions
    and helper probes. Every intermediate state at a statement boundary
    still satisfies the revocation invariant. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def instruction : Command → Code (List Event)
  | .declare x init => (declaration x init).bind fun _ => .done []
  | .invoke r => (invokeRef r false).bind fun
    | .ok _ => .done []
    | .error _ => .blocked "abrupt unguarded invocation"
  | .observe e test => (expression e).bind fun reply =>
    fetch (observe reply test) fun event => .done [event]
  | .verify r k q => (probe r k q).bind fun p => .done [.verified p.1 k p.2]

theorem stepped (c s) : effect (instruction c) s = step s c := by
  cases c with
  | declare x init =>
    rw [instruction,sequence,declared,step]
    cases declare s x init <;> rfl
  | invoke r =>
    rw [instruction,sequence,invoke_effect,step]
    cases invoke s r false with
    | none => rfl
    | some pair => rcases pair with ⟨_|_,_⟩ <;> rfl
  | observe e test =>
    rw [instruction,sequence,evaluated,step]
    cases evaluate s e with
    | none => rfl
    | some pair =>
      rcases pair with ⟨reply,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases observe reply test <;> rfl
  | verify r k q =>
    rw [instruction,sequence,probe_effect,step]
    cases verify s r k q <;> rfl

def compile := Flow.Batches.compile instruction

theorem compiled (cs s) : effect (compile cs) s = execute s cs := by
  apply Flow.Linear.Journal.exact_run stepped (fun _ => rfl)
  intro state c rest
  rw [execute]
  cases step state c with
  | none => rfl
  | some pair =>
    rcases pair with ⟨events,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases execute t rest <;> rfl

def Executed (s : World) (cs : List Command) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile cs) s)
    (Flow.VM.start (.done events) t)

theorem trace_iff {s cs events t} : Executed s cs events t ↔ Ran s cs (events,t) := by
  rw [Executed,Flow.Linear.trace_iff,compiled,execute_iff]

theorem preserved {s cs events t} (linked : Linked s.cells) (ran : Executed s cs events t) :
    Linked t.cells ∧ events.length = (cs.filter Command.observes).length :=
  ⟨(trace_iff.mp ran).linked linked,(trace_iff.mp ran).count⟩

theorem composed {s xs ys events t} (linked : Linked s.cells) :
    Executed s (xs ++ ys) events t ↔
    ∃ left m right, Executed s xs left m ∧ Linked m.cells ∧
      Executed m ys right t ∧ events = left ++ right := by
  constructor
  · intro run
    obtain ⟨left,m,right,first,last,eq⟩ := Flow.Linear.Journal.append.mp run
    exact ⟨left,m,right,first,(preserved linked first).1,last,eq⟩
  · rintro ⟨left,m,right,first,_,last,eq⟩
    exact Flow.Linear.Journal.append.mpr ⟨left,m,right,first,last,eq⟩

end JsProof.Test262.ProxyCreate.NewFlow
