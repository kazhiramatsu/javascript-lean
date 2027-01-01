import FlowAsyncRequestsDelivery
import FlowAsyncEdgePrefix

/-!
The request queue and the promise-job queue have different orders.
At every cut, delivered requests are an initial segment of submissions.
At the same cut, the recorded callback sites are exactly the labels
of the prefix of the actual job history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRequestsComposition
open AsyncGeneratorRequests
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Trace (p : Client) := (implementation p).Trace
abbrev Prefix (p : Client) := (implementation p).Prefix

def Consistent (js : List Job) (a : AsyncGeneratorRequests.State) : Prop :=
  a.actor.stream.Ordered ∧ a.history = js.map site

variable {p : Client} {s t u : World} {jobs : List Job} {n : Nat}

theorem init (x ops) (first : p.driver.start = some (x,ops)) : Consistent [] x := by
  change some (launch p) = some (x,ops) at first
  cases first
  exact ⟨p.ordered,rfl⟩

theorem step (history f a j b ops) (out : p.driver.next f a j = some (b,ops))
    (ok : Consistent history a) : Consistent (history ++ [j]) b := by
  change advance f a j = some (b,ops) at out
  cases reaction_iff.mp out with
  | record applied =>
    refine ⟨dispatch_ordered (dispatch_iff.mpr applied) ok.1,?_⟩
    rw [List.map_append,← ok.2]
    rfl

theorem intermediate (h : Prefix p n u) :
    u.data.actor.stream.Ordered ∧ u.data.history.length = n := by
  obtain ⟨js,len,ordered,history⟩ :=
    h.observe Consistent (init (p := p)) (step (p := p))
  exact ⟨ordered,by rw [history,List.length_map,len]⟩

theorem progress (h : Prefix p n u) (run : Trace p s jobs t) :
    u.data.actor.stream.buffer.delivered.map Prod.fst ++ u.data.actor.stream.buffer.pending =
      u.data.actor.stream.buffer.issued ∧
    u.data.history = (jobs.take n).map site ∧
    Reactions.Runs p.driver.engine u (jobs.drop n) t := by
  obtain ⟨fifo,history⟩ :=
    h.history run Consistent (init (p := p)) (step (p := p))
  exact ⟨fifo,history,(h.suffix run).2⟩

theorem trace_iff : Trace p s jobs t ↔ Evidence p s jobs t := by
  constructor
  · intro run
    have e := (implementation p).trace_iff.mp run
    have done := completed e
    exact ⟨e,done,done.once,e.queue,⟨e.steps.empty,e.accepted.2⟩,fun fuel => by
      rw [e.replay fuel,done.cost]⟩
  · exact fun h => (implementation p).trace_iff.mpr h.execution

theorem visits (run : Trace p s jobs t) :
    (∃ u, Prefix p n u) ↔ n ≤ p.sites.length := by
  rw [← (trace_iff.mp run).postcondition.cost]
  exact run.cut

end JsProof.Test262.AsyncRequestsComposition
