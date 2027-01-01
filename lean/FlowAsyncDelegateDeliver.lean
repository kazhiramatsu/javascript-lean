import FlowAsyncDelegateDrain

/-! Choose the observer from the resumed frame and issue the reaction
    program. Recovery may issue a second request and append more jobs.
    Confirmation uses the actual notifications from this run. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {p : AsyncDelegate.Program} {o : Origin} {proc : Process} {c : Client} {last : Machine}

def delivery (p : AsyncDelegate.Program) (o : Origin) (proc : Process) :
    Code (Client × List Turn) :=
  (observe p o proc).bind fun c =>
    .read fun state => .write {state with pending := responses proc c}
      (scheduler.drain.bind (conclude c))

theorem delivery_iff {answer : Client × List Turn} :
    Flow.Runs (Flow.plain expansion) (delivery p o proc) ⟨proc.final,s,[]⟩ answer w ↔
      client p o proc = some answer.1 ∧ answer.2 = (responses proc answer.1).map Step.turn ∧
      ∃ last, AsyncDelegate.Runs s (responses proc answer.1) last ∧
        proc.accept answer.1 last ∧ w = ⟨proc.final,last,[]⟩ := by
  obtain ⟨c,jobs⟩ := answer
  rw [delivery,Flow.Runs.bind_iff]
  dsimp only
  constructor
  · rintro ⟨observed,_,watch,run⟩
    obtain ⟨seen,rfl⟩ := observe_iff.mp watch
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.bind_iff] at run
    obtain ⟨actual,v,drain,last⟩ := run
    obtain ⟨finished,cleaned,ok,same,rfl⟩ := conclude_iff.mp last
    cases same
    obtain ⟨actual,result,steps,_⟩ := drain_complete.mp ⟨drain,finished⟩
    rw [actual] at ok
    exact ⟨seen,actual,_,steps,⟨cleaned,notification_iff.mp ok⟩,result⟩
  · rintro ⟨seen,rfl,last,steps,⟨cleaned,ok⟩,rfl⟩
    refine ⟨_,_,observe_iff.mpr ⟨seen,rfl⟩,?_⟩
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.bind_iff]
    exact ⟨_,_,(drain_complete.mpr ⟨rfl,rfl,steps,cleaned.1,cleaned.2.1⟩).1,
      conclude_iff.mpr ⟨rfl,cleaned,notification_iff.mpr ok,rfl,rfl⟩⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.delivery_iff
