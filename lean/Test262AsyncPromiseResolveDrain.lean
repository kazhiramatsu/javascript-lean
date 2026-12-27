import Test262AsyncPromiseResolveSetup

/-!
Queue exhaustion and unsupported input both fail closed. A finite execution fixes the exact minimum fuel and the complete FIFO transcript, even when an observer reports failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod
open Reactions
open Async (bind_some)

def File.runWith (p : File) (fuel : Nat) : Option Snapshot := do
  let .ready init ← p.launch | none
  return ⟨init.info,← (machine init.info).run init.world fuel⟩

def File.run (p : File) := p.runWith 64

structure Execution (p : File) (first : World) (history : List Job) (last : Snapshot) : Prop where
  start : p.launch = some (.ready ⟨last.info,first⟩)
  steps : Runs (machine last.info) first history last.world

variable {p : File} {n : Nat} {s t : World} {jobs : List Job} {last : Snapshot}

theorem runWith_iff : p.runWith n = some last ↔
    ∃ first history, Execution p first history last ∧ history.length ≤ n := by
  unfold File.runWith
  constructor
  · intro h
    obtain ⟨mode,entered,h⟩ := bind_some h
    cases mode with
    | assertion => cases h
    | ready init =>
      obtain ⟨_,run,h⟩ := bind_some h
      obtain ⟨history,steps,bound⟩ := Engine.sound run
      cases h
      exact ⟨init.world,history,⟨entered,steps⟩,bound⟩
  · rintro ⟨first,history,exec,le⟩
    obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [exec.start]
    change ((machine last.info).run first (history.length + more) >>= _) = _
    rw [exec.steps.replay more]
    rfl

theorem assertion_stops {r : Receipt} (h : p.launch = some (.assertion r s)) :
    p.runWith n = none := by
  unfold File.runWith
  rw [h]
  rfl

theorem Execution.unique {js : List Job} {final : Snapshot}
    (h : Execution p s jobs last) (k : Execution p t js final) :
    s = t ∧ jobs = js ∧ last = final := by
  cases last with
  | mk c a =>
    cases final with
    | mk d b =>
      have eq : Launch.ready ⟨c,s⟩ = Launch.ready ⟨d,t⟩ :=
        Option.some.inj (h.start.symm.trans k.start)
      cases eq
      obtain ⟨same,endEq⟩ := h.steps.deterministic k.steps
      change a = b at endEq
      cases endEq
      exact ⟨rfl,same,rfl⟩

theorem Execution.replay (h : Execution p s jobs last) (fuel : Nat) :
    p.runWith fuel = some last ↔ jobs.length ≤ fuel := by
  constructor
  · intro replay
    obtain ⟨_,_,other,ok⟩ := runWith_iff.mp replay
    rw [(h.unique other).2.1]
    exact ok
  · exact fun le => runWith_iff.mpr ⟨_,_,h,le⟩

theorem Execution.effects (h : Execution p s jobs last) :
    Delta s.record last.world.record := by
  apply h.steps.monotone World.record Delta Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ step
  exact (job_effects (c := last.info) (s := pop w) (job := j) step).effects

theorem Execution.changes (h : Execution p s jobs last) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks last.world.tasks added := by
  apply Async.change_history World.tasks (fun _ => rfl) _ h.steps
  intro w v j js q step
  have before : (pop w).tasks = { w.tasks with queue := js } := by
    change w.tasks.queue = j :: js at q
    change { w.tasks with queue := w.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (job_effects (c := last.info) (s := pop w) (job := j) step).tasks

theorem Execution.from_empty (h : Execution p s jobs last) :
    Delta (World.record {}) last.world.record :=
  (Setup.segment (launched h.start)).effects.trans h.effects

theorem Execution.measured (h : Execution p s jobs last) : Measured last.world := by
  obtain ⟨log,eq,seq,n⟩ := h.from_empty.events
  change last.world.trace = log at eq
  unfold Measured
  rw [eq]
  refine ⟨seq,?_⟩
  intro key
  have count : used last.world.claimed key = 0 + wins key log := n key
  rw [Nat.zero_add] at count
  exact ⟨count.symm,by rw [← count]; exact used_le _ _⟩

theorem Execution.fifo {id : Nat} {ks : List Tag}
    (h : Execution p s jobs last)
    (valid : id < s.tasks.fresh) (waiting : s.tasks.lookup id = some (.pending ks)) :
    (∃ more, last.world.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ last.world.tasks.lookup id = some (.settled r) ∧
      jobs = s.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := h.changes
  rcases change.waiting valid waiting with remains | ⟨r,l,f,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,f,ok,done,by rw [q,order]⟩

theorem Execution.settled {id : Nat} {r : Async.Outcome}
    (h : Execution p s jobs last) (valid : id < s.tasks.fresh)
    (ready : s.tasks.lookup id = some (.settled r)) :
    last.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := h.changes
  exact change.retain valid ready

end JsProof.Test262.AsyncPromiseResolve
