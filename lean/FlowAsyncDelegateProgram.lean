import FlowAsyncDelegatePrefix
import FlowAsyncDelegateDeliver
import FlowRun

/-! The entire call, continuation, observer and drain are one machine
    run. Arbitrary successful outputs determine both the original
    execution witnesses and the exact terminal world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {p : AsyncDelegate.Program} {o : Origin} {proc : Process} {c : Client} {last : Machine}

structure Receipt where
  origin : Origin
  opening : Machine
  result : Process
  observer : Client
  turns : List Turn

def compile (p : AsyncDelegate.Program) : Code Receipt :=
  (initialRequest p).bind fun start =>
    (delivery p start.origin start.result).bind fun answer =>
      .done ⟨start.origin,start.tasks,start.result,answer.1,answer.2⟩

def Evaluates (p : AsyncDelegate.Program) (r : Receipt) (w : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile p) (first p))
    (Flow.VM.start (.done r) w)

variable {r : Receipt}

theorem execution_iff :
    Evaluates p r w ↔
      Execution p r.origin r.result r.observer r.opening w.machine ∧
      r.turns = (responses r.result r.observer).map Step.turn ∧
      w = ⟨r.result.final,w.machine,[]⟩ := by
  rw [Evaluates,Flow.VM.execution_iff,compile,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨origin,opening,result⟩,_,first,rest⟩
    obtain ⟨started,checked,launched,advanced,rfl⟩ := first_iff.mp first
    obtain ⟨⟨observer,turns⟩,_,issued,last⟩ := Flow.Runs.bind_iff.mp rest
    cases last
    obtain ⟨seen,history,final,ran,accepted,rfl⟩ := delivery_iff.mp issued
    exact ⟨⟨started,checked,advanced,seen,launched,(delay_then_response launched).mpr ran,
      accepted⟩,history,rfl⟩
  · rintro ⟨run,history,endpoint⟩
    refine ⟨⟨r.origin,r.opening,r.result⟩,_,
      first_iff.mpr ⟨run.started,run.checked,run.opened,run.resumed,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(r.observer,r.turns),w,?_,.done⟩⟩
    exact delivery_iff.mpr ⟨run.observed,history,w.machine,
      (delay_then_response run.opened).mp run.ran,run.accepted,endpoint⟩

theorem complete_queue (run : Evaluates p r w) :
    Drains r.result.final r.opening (r.result.timeline r.observer) w.machine := by
  have full := (execution_iff.mp run).1
  exact drains_iff.mpr ⟨full.ran,full.accepted.1.1,full.accepted.1.2.1⟩

theorem post (run : Evaluates p r w) :
    AsyncDelegate.Post p r.origin r.result r.observer r.opening w.machine :=
  AsyncDelegate.effects (execution_iff.mp run).1

theorem unique {other : Receipt} {v : World} (one : Evaluates p r w)
    (two : Evaluates p other v) : r = other ∧ w = v :=
  (Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)

theorem executable :
    Evaluates p r w ↔ ∃ n, Flow.run expansion n (compile p) (first p) = .done r w :=
  Flow.VM.execution_iff.trans (Flow.run_iff (m:=Flow.plain expansion))

theorem stable (run : Evaluates p r w) :
    ∃ n, ∀ k ≥ n, Flow.run expansion k (compile p) (first p) = .done r w :=
  (Flow.VM.execution_iff.mp run).complete

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.execution_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.complete_queue
#print axioms JsProof.Test262.AsyncDelegateComposition.post
#print axioms JsProof.Test262.AsyncDelegateComposition.unique
#print axioms JsProof.Test262.AsyncDelegateComposition.executable
#print axioms JsProof.Test262.AsyncDelegateComposition.stable
