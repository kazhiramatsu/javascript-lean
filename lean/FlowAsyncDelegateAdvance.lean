import FlowAsyncDelegateTurn
import FlowAsyncDelegateOpen

/-! The initial call may fail synchronously, await a native result,
    or first enqueue thenable assimilation. Derive exactly the
    recorded suspension, resume snapshot and shared queue prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {q : Setup} {o : Origin} {proc : Process}

def process (q : Setup) : Motion → Code Process
  | .immediate err => .read fun state =>
      .done ⟨.none,state.heap,.failed err,state.heap⟩
  | .queued input => wakeup q input (.awaiting input)
  | .deferred fn => (host q fn).bind fun input =>
      wakeup q input (.assimilating fn input)

theorem process_iff :
    Flow.Runs sys (process q o.mode) ⟨o.sync,s,xs⟩ proc w ↔
      Advanced q o proc ∧ ∃ t, AsyncDelegate.Runs s (proc.delay.steps proc.answer) t ∧
        w = ⟨proc.final,t,xs⟩ := by
  constructor
  · intro ran
    cases mode : o.mode with
    | immediate err =>
      rw [mode,process,Flow.Runs.read_iff,Flow.Runs.done_iff] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨.immediate mode,_,.idle,rfl⟩
    | queued input =>
      rw [mode,process,wakeup_iff] at ran
      obtain ⟨a,g,t,resumed,move,rfl,rfl⟩ := ran
      exact ⟨.awaiting mode resumed,t,.next move .idle,rfl⟩
    | deferred fn =>
      rw [mode,process,Flow.Runs.bind_iff] at ran
      obtain ⟨input,_,first,last⟩ := ran
      obtain ⟨_,_,called,entered,rfl⟩ :=
        (turn_iff_live (deferred_exact q fn)).mp first
      obtain ⟨a,g,t,resumed,move,rfl,rfl⟩ := wakeup_iff.mp last
      exact ⟨.deferred mode called resumed,t,.next entered (.next move .idle),rfl⟩
  · rintro ⟨advanced,t,steps,rfl⟩
    cases advanced with
    | immediate mode =>
      cases steps
      rw [mode,process]
      exact .read .done
    | awaiting mode resumed =>
      cases steps with
      | next move last =>
        cases last
        rw [mode,process,wakeup_iff]
        exact ⟨_,_,_,resumed,move,rfl,rfl⟩
    | deferred mode called resumed =>
      cases steps with
      | next first rest =>
        cases rest with
        | next move last =>
          cases last
          rw [mode,process,Flow.Runs.bind_iff]
          exact ⟨_,_,(turn_iff_live (deferred_exact _ _)).mpr ⟨_,_,called,first,rfl⟩,
            wakeup_iff.mpr ⟨_,_,_,resumed,move,rfl,rfl⟩⟩

theorem arrival_unique {p : AsyncDelegate.Program} (openStep : proc.opening p = some s)
    (run : AsyncDelegate.Runs s (proc.delay.steps proc.answer) t) :
    t = readyClient proc.delay proc.answer p.observer.tail := by
  obtain ⟨_,launched,steps⟩ := arrival proc.delay proc.answer p.observer.tail
  cases Option.some.inj (openStep.symm.trans launched)
  exact Option.some.inj ((execute_iff.mpr run).symm.trans (execute_iff.mpr steps))

theorem split (run : AsyncDelegate.Runs s (xs ++ ys) t) :
    ∃ u, AsyncDelegate.Runs s xs u ∧ AsyncDelegate.Runs u ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.idle,run⟩
  | cons x xs ih =>
    rw [List.cons_append] at run
    cases run with
    | next first rest =>
      obtain ⟨_,a,b⟩ := ih rest
      exact ⟨_,.next first a,b⟩

theorem delay_then_response {p : AsyncDelegate.Program} {c : Client}
    (openStep : proc.opening p = some s) :
    AsyncDelegate.Runs s (proc.timeline c) t ↔
      AsyncDelegate.Runs (readyClient proc.delay proc.answer p.observer.tail)
        (respond proc.delay.base proc.answer c.route) t := by
  constructor
  · intro run
    obtain ⟨_,first,rest⟩ := split (xs:=proc.delay.steps proc.answer)
      (ys:=respond proc.delay.base proc.answer c.route) run
    rw [arrival_unique openStep first] at rest
    exact rest
  · intro run
    obtain ⟨_,launched,steps⟩ := arrival proc.delay proc.answer p.observer.tail
    cases Option.some.inj (openStep.symm.trans launched)
    exact steps.join run

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.process_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.arrival_unique
#print axioms JsProof.Test262.AsyncDelegateComposition.split
#print axioms JsProof.Test262.AsyncDelegateComposition.delay_then_response
