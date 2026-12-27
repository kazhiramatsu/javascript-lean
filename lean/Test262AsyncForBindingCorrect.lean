import Test262AsyncForBindingObserver

/-!
The judgement quantifies over an actual run, independently of the
checker's budget. A successful run can be replayed with precisely any
budget at least the number of jobs in its unique execution history.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Reactions
open Async (bind_some)
open Destructuring (State)

def Accepted (p : Program) (s : World) : Prop := s.valid p = true ∧ AsyncGen.Accepted s.core

structure Execution (p : Program) (helpers : Bool) (s : World) (jobs : List Job)
    (t : World) : Prop where
  start : launch p = some s
  steps : Runs (engine p helpers) s jobs t
  accepted : Accepted p t

def Program.Passes (p : Program) (helpers : Bool) : Prop :=
  ∃ s jobs t, Execution p helpers s jobs t

variable {p : Program} {helpers : Bool} {s t u : World} {jobs : List Job}

theorem Program.sound {n : Nat} (h : p.run helpers n = some t) :
    ∃ first history, launch p = some first ∧ Runs (engine p helpers) first history t ∧
      history.length ≤ n := by
  unfold Program.run at h
  obtain ⟨first,start,h⟩ := bind_some h
  obtain ⟨log,steps,budget⟩ := Engine.sound h
  exact ⟨first,log,start,steps,budget⟩

theorem Program.checked (h : p.check helpers = true) : p.Passes helpers := by
  unfold Program.check at h
  cases eval : p.run helpers 8 with
  | none => rw [eval] at h; cases h
  | some t =>
    rw [eval,Option.any_some,Bool.and_eq_true] at h
    obtain ⟨first,log,start,steps,_⟩ := Program.sound eval
    exact ⟨first,log,t,start,steps,h.1,t.core.verdict_iff.mp (of_decide_eq_true h.2)⟩

theorem Execution.deterministic {first : World} {other : List Job}
    (x : Execution p helpers s jobs t) (y : Execution p helpers first other u) :
    s = first ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (x.start.symm.trans y.start)
  subst first
  exact ⟨rfl,x.steps.deterministic y.steps⟩

theorem Program.refute {n : Nat} (h : p.run helpers n = some t)
    (bad : ¬ Accepted p t) : ¬ p.Passes helpers := by
  rintro ⟨first,log,last,ok⟩
  obtain ⟨other,history,start,steps,_⟩ := Program.sound h
  have eq := Option.some.inj (start.symm.trans ok.start)
  subst other
  have final := (steps.deterministic ok.steps).2
  subst last
  exact bad ok.accepted

theorem Execution.replay (h : Execution p helpers s jobs t) (n : Nat) :
    p.run helpers n = some t ↔ jobs.length ≤ n := by
  unfold Program.run
  rw [h.start]
  constructor
  · intro eval
    exact (h.steps.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.steps.replay extra

theorem Ordered.binding {r d final} (h : Ordered p helpers s jobs t r d final) :
    Applied p helpers s.start r d ∧ after p r d = some final := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,earlier,first,_,second,_⟩ := h
  have result := first.result
  rw [earlier.frame.1] at result
  exact ⟨applies_iff.mp result,second.observer⟩

-- The close is issued with the same constructor as the subsequently
-- delivered rejection. Any writes in d precede that asynchronous close.
theorem Ordered.rejected {e d final} (h : Ordered p helpers s jobs t (.error e) d final) :
    ∃ a j b c k w kind reason,
      BindStep p helpers a j b (.error e) d ∧
      InspectStep p helpers c k w (.error e) d final ∧
      fault e = some kind ∧ ((pop a).core.push .resume).close (some kind) = some b.core ∧
      (pop c).core.fault reason = some kind ∧
      ∃ dest, AsyncGen.observe ((pop c).core.push .inspect) dest p.observer (.rejected reason) =
        some w.core := by
  obtain ⟨_,j,_,k,_,a,b,c,w,_,_,first,_,second,_⟩ := h
  obtain ⟨kind,known,close⟩ := advance_throw.mp first.scheduled
  obtain ⟨dest,result,seen,observed⟩ := second.received
  cases result with
  | fulfilled => cases seen
  | rejected reason =>
    rw [delivered,known,Bool.and_eq_true] at seen
    exact ⟨a,j,b,c,k,w,kind,reason,first,second,known,close,of_decide_eq_true seen.2,dest,observed⟩

theorem Ordered.returned {d final} (h : Ordered p helpers s jobs t (.ok ()) d final)
    (early : p.returns = true) :
    ∃ a j b, BindStep p helpers a j b (.ok ()) d ∧
      ((pop a).core.push .resume).close none = some b.core := by
  obtain ⟨_,j,_,_,_,a,b,_,_,_,_,first,_,_,_⟩ := h
  have ready := first.scheduled
  rw [advance_return early] at ready
  exact ⟨a,j,b,first,ready⟩

theorem Ordered.counted {d final} (h : Ordered p helpers s jobs t (.ok ()) d final)
    (again : p.returns = false) (accepted : matchesExit p (.ok ()) d = true) :
    ∃ a j b n, BindStep p helpers a j b (.ok ()) d ∧ p.observer = .count n ∧
      Destructuring.global d "iterCount" = some (.num n) ∧ n = a.core.count+1 ∧
      { ((pop a).core.push .resume) with count := n }.pull = some b.core := by
  obtain ⟨_,j,_,_,_,a,b,_,_,_,_,first,_,_,_⟩ := h
  unfold matchesExit at accepted
  cases seen : p.observer <;> rw [seen] at accepted
  · rename_i n
    have value := of_decide_eq_true accepted
    obtain ⟨counter,more⟩ := advance_count again first.scheduled
    have exactCount := Destructuring.Value.num.inj (Option.some.inj (value.symm.trans counter))
    subst n
    exact ⟨a,j,b,_,first,rfl,counter,rfl,more⟩
  · cases accepted
  · cases accepted
  · cases accepted

structure Post (p : Program) (helpers : Bool) (s : World) (jobs : List Job)
    (t : World) (r : Exit) (d final : State) : Prop where
  execution : Execution p helpers s jobs t
  input : Supplied p s.start
  order : Ordered p helpers s jobs t r d final
  bound : Applied p helpers s.start r d
  observer : Destructuring.Sequence (Destructuring.test false) (outside d) p.after final
  retained : Retained d final p.after
  satisfies : matchesExit p r d = true
  result : t.stage = .observed r d final
  queue : ∃ added, jobs = s.core.tasks.queue ++ added ∧ Async.Change s.core.tasks t.core.tasks added
  pulls : AsyncGen.pulls t.core.trace = t.core.count+1
  consumed : t.core.remaining = []
  fetched : AsyncGen.fetched t.core.trace = 1
  notified : Async.GoodEvents t.core.host.trace
  replay : ∀ n, p.run helpers n = some t ↔ jobs.length ≤ n

theorem Execution.effects (h : Execution p helpers s jobs t) :
    ∃ r d final, Post p helpers s jobs t r d final := by
  obtain ⟨valid,ok⟩ := h.accepted
  have init := h.start
  have run := h.steps
  obtain ⟨origin,_,waiting⟩ := launch_at init
  unfold World.valid at valid
  cases finished : t.stage <;> rw [finished] at valid
  · cases valid
  · cases valid
  · rename_i r d final
    have history := ordered run waiting finished
    obtain ⟨applied,observed⟩ := history.binding
    obtain ⟨seen,retained⟩ := seen_after valid observed
    obtain ⟨pulls,empty,one⟩ := fetched_one init run
    exact ⟨r,d,final,h,supplied origin,history,applied,seen,retained,valid,finished,
      job_promises run,pulls,empty,one,host_events init run ok,h.replay⟩

theorem Program.postcondition (ok : p.Passes helpers) :
    ∃ first history last r d final, Post p helpers first history last r d final := by
  obtain ⟨first,history,last,exec⟩ := ok
  exact ⟨first,history,last,exec.effects⟩

end JsProof.Test262.AsyncForBinding
