import FlowLinearTicks
import FlowAsyncEdgeDriver

/-!
Expose a VM run after the launch and n jobs, independently of any
terminal acceptance test. Each induction step carries the event that
actually left the FIFO and the command stream that was committed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}

variable {d : Driver K D} {s t u : World K D} {n : Nat}

def Implementation.Prefix (m : Implementation d) (n : Nat) (u : World K D) : Prop :=
  ∃ s, (∀ seed, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start m.start ⟨seed,{}⟩)
    (Flow.VM.start (.done ()) s)) ∧ LinearJobs.Prefix m.processor s n u

theorem Implementation.prefix_iff (m : Implementation d) :
    m.Prefix n u ↔ ∃ s, d.launch = some s ∧ LinearJobs.Prefix m.processor s n u := by
  constructor
  · rintro ⟨first,init,cut⟩
    exact ⟨first,(m.launch first.data _).mp (Flow.Linear.trace_iff.mp (init _)),cut⟩
  · rintro ⟨first,init,cut⟩
    exact ⟨first,fun _ => Flow.Linear.trace_iff.mpr ((m.launch _ _).mpr init),cut⟩

theorem Implementation.Prefix.suffix {m : Implementation d} {js : List (Async.Job K)}
    (cut : m.Prefix n u) (run : m.Trace s js t) :
    n ≤ js.length ∧ Reactions.Runs d.engine u (js.drop n) t := by
  obtain ⟨_,start,prior⟩ := m.prefix_iff.mp cut
  have exec := m.trace_iff.mp run
  cases Option.some.inj (start.symm.trans exec.start)
  exact prior.suffix exec.steps

theorem Implementation.Prefix.observe {m : Implementation d}
    (cut : m.Prefix n u) (I : List (Async.Job K) → D → Prop)
    (base : ∀ x ops, d.start = some (x,ops) → I [] x)
    (next : ∀ history fresh x j y ops, d.next fresh x j = some (y,ops) →
      I history x → I (history ++ [j]) y) :
    ∃ history, history.length = n ∧ I history u.data := by
  obtain ⟨s,start,part⟩ := m.prefix_iff.mp cut
  obtain ⟨ops,init⟩ := (AsyncEdge.sent start).1
  have first := base _ _ init
  suffices ∀ k t, LinearJobs.Prefix m.processor s k t →
      ∃ history, history.length = k ∧ I history t.data from this n u part
  intro k
  induction k with
  | zero =>
    intro t atStart
    cases LinearJobs.prefix_zero.mp atStart
    exact ⟨[],rfl,first⟩
  | succ k ih =>
    intro t h
    obtain ⟨mid,prior,last⟩ := (LinearJobs.prefix_add (n := k) (k := 1)).mp h
    obtain ⟨history,count,known⟩ := ih _ prior
    obtain ⟨z,step,done⟩ := LinearJobs.prefix_succ.mp last
    cases LinearJobs.prefix_zero.mp done
    rw [Reactions.Engine.step] at step
    obtain ⟨j,_,applied⟩ := AsyncEdge.bind_some step
    obtain ⟨more,issued⟩ := (AsyncEdge.sent applied).1
    exact ⟨history ++ [j],by rw [List.length_append,count]; rfl,
      next history mid.tasks.fresh mid.data j _ more issued known⟩

theorem Implementation.Trace.cut {m : Implementation d} {js : List (Async.Job K)}
    (run : m.Trace s js t) : (∃ mid, m.Prefix n mid) ↔ n ≤ js.length := by
  constructor
  · rintro ⟨_,h⟩
    exact (h.suffix run).1
  · intro le
    have exec := m.trace_iff.mp run
    obtain ⟨mid,h⟩ := (LinearJobs.splittable (m := m.processor) exec.steps).mpr le
    exact ⟨mid,m.prefix_iff.mpr ⟨s,exec.start,h⟩⟩

theorem Implementation.Prefix.history {m : Implementation d} {js : List (Async.Job K)}
    (cut : m.Prefix n u) (run : m.Trace s js t) (I : List (Async.Job K) → D → Prop)
    (base : ∀ x ops, d.start = some (x,ops) → I [] x)
    (next : ∀ history fresh x j y ops, d.next fresh x j = some (y,ops) →
      I history x → I (history ++ [j]) y) :
    I (js.take n) u.data := by
  have exec := m.trace_iff.mp run
  obtain ⟨_,launched,part⟩ := m.prefix_iff.mp cut
  cases Option.some.inj (launched.symm.trans exec.start)
  obtain ⟨ops,init⟩ := (AsyncEdge.sent launched).1
  suffices ∀ (k : Nat) (a : World K D) jobs done, I done a.data →
      Reactions.Runs d.engine a jobs t → LinearJobs.Prefix m.processor a k u →
      I (done ++ jobs.take k) u.data by
    exact this n _ _ [] (base _ _ init) exec.steps part
  intro k
  induction k with
  | zero =>
    intro a jobs done invariant _ here
    cases LinearJobs.prefix_zero.mp here
    rw [List.take_zero,List.append_nil]
    exact invariant
  | succ k ih =>
    intro a jobs done invariant steps part
    obtain ⟨v,step,more⟩ := LinearJobs.prefix_succ.mp part
    change d.engine.step a = some v at step
    rw [Reactions.Engine.step] at step
    cases steps with
    | idle empty => rw [empty] at step; cases step
    | @next _ b _ j _ rest head job tail =>
      rw [head] at step
      change d.engine.handle (d.engine.pop a) j = some v at step
      cases Option.some.inj (step.symm.trans job)
      obtain ⟨moreOps,issued⟩ := (AsyncEdge.sent step).1
      have h := next done a.tasks.fresh a.data j _ moreOps issued invariant
      have all := ih _ rest _ h tail more
      rw [List.append_assoc] at all
      exact all

end JsProof.Test262.AsyncEdgeComposition
