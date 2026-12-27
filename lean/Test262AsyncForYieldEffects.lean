import Test262AsyncForYieldCorrect

/-!
Normal resumption performs the delayed write before exhausting the
outer loop. An early return closes pending inner iterators before the
outer close reaction. A completed generator has no stack left to unwind.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Destructuring (Sequence)
open Destructuring.Yielding (locate continueWith Closed)

variable {p : Program} {strict : Bool} {s t : World} {jobs : List Job} {obs : Summary}

theorem Post.suspended (h : Post p strict s jobs t obs) (active : p.yields = true) :
    ∃ pause, obs.last.call.first.pause = some pause ∧
      (locate strict 24 p.loop.target s.input.value []).run s.input.data =
        some (.ok pause,obs.last.call.first.data) := by
  have reached := h.seen.processed.called.first
  cases found : obs.last.call.first.pause with
  | none => cases (finished reached found).1.symm.trans active
  | some pause => exact ⟨pause,rfl,(located reached found).2⟩

theorem Post.next {v} (h : Post p strict s jobs t obs) (req : p.request = .next v)
    (ok : obs.last.result = .ok ()) :
    ∃ pause middle finish,
      obs.last.call.first.pause = some pause ∧
      (continueWith strict pause v).run obs.last.call.before = some (.ok (),middle) ∧
      Sequence (Destructuring.Write.observe false) middle p.loop.body finish ∧
      (Destructuring.test false (.bump "iterCount")).run finish = some (.ok (),obs.last.data) ∧
      jobs.flatMap marks = [.head,.publish,.first (ready 0),.drain,
        .second (ready obs.last.call.id),.done] := by
  have ran := h.seen.processed.resumed
  rw [req] at ran
  obtain ⟨route,pause,middle,finish,stop,wrote,body,counted⟩ := normal_next ran ok
  refine ⟨pause,middle,finish,stop,wrote,body,counted,?_⟩
  rw [h.trace,Summary.path,Last.path,route,ok]
  dsimp only
  rw [Last.active,req]
  have hd : obs.last.call.first.done = false := by rw [First.done,stop]; rfl
  dsimp only [Invocation.path,First.path]
  rw [hd]
  rfl

theorem Post.returning (h : Post p strict s jobs t obs) (active : p.yields = true)
    (req : p.request = .returning) :
    ∃ pause, obs.last.call.first.pause = some pause ∧
      Closed pause.active obs.last.call.before (.ok ()) obs.last.data obs.last.result ∧
      jobs.flatMap marks = [.head,.publish,.first (ready 0),.returning,.closed,
        .second (reply obs.last.call.id obs.last.result),.done] := by
  obtain ⟨pause,found,_⟩ := h.suspended active
  have ran := h.seen.processed.resumed
  rw [req] at ran
  have done := (returned ran).2
  rw [found] at done
  obtain ⟨route,closed⟩ := done
  refine ⟨pause,found,closed,?_⟩
  rw [h.trace,Summary.path,Last.path,route]
  dsimp only
  rw [Last.active,req]
  have hd : obs.last.call.first.done = false := by rw [First.done,found]; rfl
  dsimp only [Invocation.path,First.path]
  rw [hd]
  rfl

theorem Post.completed (h : Post p strict s jobs t obs) (inactive : p.yields = false) :
    p.request = .returning ∧ obs.last.call.first.pause = none ∧
    AsyncForWrite.Applied strict false p.base s.input (.ok ()) obs.last.call.first.data ∧
    obs.last.data = obs.last.call.before ∧ obs.last.result = .ok () ∧
    jobs.flatMap marks = [.head,.drain,.first (ready 0),.returning,
      .second (ready obs.last.call.id),.done] := by
  have reached := h.seen.processed.called.first
  have found : obs.last.call.first.pause = none := by
    cases seen : obs.last.call.first.pause with
    | none => rfl
    | some => cases inactive.symm.trans (located reached seen).1
  have assigned := (finished reached found).2
  have ran := h.seen.processed.resumed
  cases req : p.request <;> rw [req] at ran
  · obtain ⟨_,_,stop,_⟩ := resumed ran
    cases found.symm.trans stop
  · have done := (returned ran).2
    rw [found] at done
    obtain ⟨route,ok,same⟩ := done
    refine ⟨rfl,found,assigned,same,ok,?_⟩
    rw [h.trace,Summary.path,Last.path,route,ok]
    dsimp only
    rw [Last.active,req]
    have hd : obs.last.call.first.done = true := by rw [First.done,found]; rfl
    dsimp only [Invocation.path,First.path]
    rw [hd]
    rfl

-- A concrete wrong assertion contradicts every execution, independently
-- of the nine-job budget used to discover positive certificates.
theorem Program.refute_done (active : p.yields = true) {checks : List Check}
    (wrong : p.first = .done (.flag true) :: checks) : ¬ p.Passes strict := by
  intro pass
  obtain ⟨_,_,_,_,h⟩ := Program.postcondition pass
  obtain ⟨_,stop,_⟩ := h.suspended active
  have observed := h.before
  rw [wrong,First.done,stop] at observed
  cases observed with
  | cons compared _ => cases compared

end JsProof.Test262.AsyncForYield
