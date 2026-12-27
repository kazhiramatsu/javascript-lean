import Test262AsyncForBindingOrder

/-!
The scheduler leaves existing settlements intact. Any waiting subscribers
still wait in order, or run contiguously in the actual history. The metrics
of the base for-await machine apply also to the richer binding semantics.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Reactions
open Async (bind_some)
open Destructuring (State)

variable {p : Program} {helpers : Bool} {s t : World} {history : List Job}

theorem advance_throw {core last : AsyncGen.World} {d : State} {e : Destructuring.Error} :
    advance p core d (.error e) = some last ↔
    ∃ reason, fault e = some reason ∧ core.close (some reason) = some last := by
  rw [advance]
  constructor
  · exact bind_some
  · rintro ⟨reason,expected,scheduled⟩
    rw [expected]
    exact scheduled

theorem advance_return {core : AsyncGen.World} {d : State} (stop : p.returns = true) :
    advance p core d (.ok ()) = core.close none := by
  rw [advance,stop]
  rfl

theorem advance_count {core last : AsyncGen.World} {d : State} (more : p.returns = false)
    (h : advance p core d (.ok ()) = some last) :
    Destructuring.global d "iterCount" = some (.num (core.count+1)) ∧
    { core with count := core.count+1 }.pull = some last := by
  rw [advance,more] at h
  cases value : Destructuring.global d "iterCount" <;> rw [value] at h
  · cases h
  · rename_i v
    cases v with
    | num n =>
      obtain ⟨_,ok,next⟩ := bind_some h
      by_cases eq : n = core.count+1
      · subst n; exact ⟨rfl,next⟩
      · simp only [guard,eq] at ok
        cases ok
    | _ => cases h

theorem advance_frame {core last : AsyncGen.World} {d : State} {r : Exit}
    (h : advance p core d r = some last) : AsyncGen.Segment 0 core last := by
  cases r with
  | error e =>
    obtain ⟨_,_,close⟩ := advance_throw.mp h
    exact AsyncGen.Segment.close close
  | ok v =>
    cases v
    cases stop : p.returns with
    | true =>
      rw [advance_return stop] at h
      exact AsyncGen.Segment.close h
    | false =>
      have more := (advance_count stop h).2
      exact AsyncGen.Block.counted (AsyncGen.Segment.pull more)

theorem Delta.segment (h : Delta p helpers s t) : AsyncGen.Segment 0 s.core t.core := by
  cases h with
  | same _ _ frame => exact frame
  | bound _ _ _ _ next =>
    exact (AsyncGen.Segment.push s.core .resume rfl rfl).trans (advance_frame next)
  | observed _ _ _ _ resumed =>
    exact (AsyncGen.Segment.push s.core .inspect rfl rfl).trans
      (AsyncGen.Segment.fromObserve resumed)

theorem job_effects (run : Runs (engine p helpers) s history t) :
    AsyncGen.Delta 0 s.core.record t.core.record := by
  apply run.monotone (fun w => w.core.record) (AsyncGen.Delta 0)
    AsyncGen.Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js q h
  have edge : Step p helpers w j v := ⟨⟨js,q⟩,h⟩
  exact edge.effects.segment.effects

theorem job_promises (run : Runs (engine p helpers) s history t) :
    ∃ added, history = s.core.tasks.queue ++ added ∧ Async.Change s.core.tasks t.core.tasks added := by
  apply Async.change_history (fun w => w.core.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have edge : Step p helpers w j v := ⟨⟨js,q⟩,h⟩
  have before : (pop w).core.tasks = { w.core.tasks with queue := js } := by
    change { w.core.tasks with queue := w.core.tasks.queue.tail } = _
    change w.core.tasks.queue = _ at q
    rw [q]
    rfl
  rw [← before]
  exact edge.effects.segment.tasks

theorem subscribers {id : Nat} {ks : List AsyncGen.Tag}
    (run : Runs (engine p helpers) s history t) (valid : id < s.core.tasks.fresh)
    (pending : s.core.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.core.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.core.tasks.lookup id = some (.settled r) ∧
      history = s.core.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid pending with remains | ⟨r,pre,post,ok,final,order⟩
  · exact .inl remains
  · exact .inr ⟨r,pre,post,ok,final,by rw [← order]; exact q⟩

theorem launch_at (init : launch p = some s) :
    initial p = some s.start ∧ AsyncGen.launch (protocol p) = some s.core ∧ s.stage = .waiting := by
  unfold launch at init
  obtain ⟨_,start,init⟩ := bind_some init
  obtain ⟨_,call,init⟩ := bind_some init
  cases init
  exact ⟨start,call,rfl⟩

theorem all_effects (init : launch p = some s) (run : Runs (engine p helpers) s history t) :
    AsyncGen.Delta 1 (AsyncGen.fresh (protocol p)).record t.core.record :=
  (AsyncGen.Segment.fromLaunch (launch_at init).2.1).effects.trans (job_effects run)

theorem fetched_one (init : launch p = some s) (run : Runs (engine p helpers) s history t) :
    AsyncGen.pulls t.core.trace = t.core.count+1 ∧ t.core.remaining = [] ∧
    AsyncGen.fetched t.core.trace = 1 := by
  obtain ⟨xs,trace,count,tail,len⟩ := (all_effects init run).events
  change t.core.trace = (AsyncGen.fresh (protocol p)).trace ++ xs at trace
  change t.core.count+1 = 0 + AsyncGen.pulls xs at count
  rw [Nat.zero_add] at count
  obtain ⟨started,read⟩ := AsyncGen.empty_counts (protocol p)
  have empty : t.core.remaining = [] := by
    change t.core.remaining = [carrier].drop (AsyncGen.pulls xs) at tail
    rw [tail,← count]
    exact List.drop_eq_nil_of_le (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨?_,empty,?_⟩
  · rw [trace,AsyncGen.pulls_append,started,Nat.zero_add,count]
  · change t.core.remaining.length + AsyncGen.fetched xs = 1 at len
    rw [empty,List.length_nil,Nat.zero_add] at len
    rw [trace,AsyncGen.fetched_append,read,Nat.zero_add,len]

theorem host_events (init : launch p = some s) (run : Runs (engine p helpers) s history t)
    (ok : AsyncGen.Accepted t.core) : Async.GoodEvents t.core.host.trace := by
  obtain ⟨reports,checks⟩ := Async.Effects.observed (all_effects init run).host
  obtain ⟨_,clear,v,once,success⟩ := ok.reported
  exact ⟨Async.no_failed_check (checks.symm.trans clear),v,reports.symm.trans once,success⟩

end JsProof.Test262.AsyncForBinding
