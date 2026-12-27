import Test262AsyncPromisePrototypeSetup

/-!
A structural theorem for every callback pair and payload. The first observer receives the result established by the heap operations. Only the retained method case runs an assimilation job first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open PromiseMethod (World Pair Tag Job deferredJob)
open Async (bind_some)

def stepToNotice (change : Pattern) (r : Ready) : Option World :=
  match change with
  | .inherited .call => PromiseMethod.engine.step r.world
  | _ => some r.world

def notice (f : File) (r : Ready) := Tag.reaction r.before.fresh (.thenPair f.yes f.no)

def fromQueue (f : File) (r : Ready) : List Job :=
  match f.change with
  | .inherited .call => [deferredJob r.group.cap.dest (.object result) captured]
  | _ => [(notice f r,f.change.expected)]

def resultingHeap : Product → Pattern → Heap
  | _,.inherited .get => changedLog
  | _,.inherited .call => plainHeap
  | op,.indexed v => output op v

structure Arrived (f : File) (r : Ready) (t : World) : Prop where
  heap : r.heap = resultingHeap f.kind f.change
  original : r.world.tasks.queue = fromQueue f r
  restored : r.world.getThen (.object result) = .none
  queue : t.tasks.queue = [(notice f r,f.change.expected)]
  allocated : r.group.cap.dest < t.tasks.fresh
  settled : t.tasks.lookup r.group.cap.dest = some (.settled f.change.expected)
  claimed : t.claimed.contains r.group.cap.token = true

set_option maxRecDepth 14000 in
set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 2000000 in
theorem arrival (f : File) :
    ∃ r t, f.launch = some r ∧ stepToNotice f.change r = some t ∧ Arrived f r t := by
  obtain ⟨kind,change,yes,no,chained⟩ := f
  cases kind <;> cases chained <;> cases change with
  | indexed v => exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,Nat.zero_lt_succ _,rfl,rfl⟩
  | inherited hook =>
    cases hook <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,Nat.zero_lt_succ _,rfl,rfl⟩

structure Snapshot where
  start : Ready
  notified : World
  last : World
  deriving Repr

def File.run (f : File) : Option Snapshot := do
  let start ← f.launch
  let notified ← stepToNotice f.change start
  let final ← PromiseMethod.engine.run notified f.links.length
  return ⟨start,notified,final⟩

def File.Execution (f : File) (s : Snapshot) : Prop :=
  f.launch = some s.start ∧ stepToNotice f.change s.start = some s.notified ∧
    ∃ jobs, Reactions.Runs PromiseMethod.engine s.notified jobs s.last ∧ jobs.length ≤ f.links.length

theorem File.run_iff (f : File) (s : Snapshot) : f.run = some s ↔ f.Execution s := by
  unfold run
  constructor
  · intro ok
    obtain ⟨start,launch,ok⟩ := bind_some ok
    obtain ⟨notified,ready,ok⟩ := bind_some ok
    obtain ⟨last,jobs,ok⟩ := bind_some ok
    cases ok
    exact ⟨launch,ready,Reactions.Engine.sound jobs⟩
  · rintro ⟨launch,ready,jobs,run,len⟩
    rw [launch]
    change (stepToNotice f.change s.start >>= _) = _
    rw [ready]
    change (PromiseMethod.engine.run s.notified f.links.length >>= _) = _
    obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le len
    rw [eq,run.replay extra]
    rfl

variable {f : File} {s t : Snapshot}

theorem File.Execution.unique (x : f.Execution s) (y : f.Execution t) : s = t :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

theorem File.Execution.arrived (run : f.Execution s) : Arrived f s.start s.notified := by
  obtain ⟨r,v,h,k,arrived⟩ := arrival f
  rw [run.1] at h
  cases h
  rw [run.2.1] at k
  cases k
  exact arrived

def prior (p : Pattern) (r : Ready) : List Job :=
  match p with
  | .inherited .call => [deferredJob r.group.cap.dest (.object result) captured]
  | _ => []

theorem File.Execution.history (run : f.Execution s) :
    ∃ after, Reactions.Runs PromiseMethod.engine s.start.world
      (prior f.change s.start ++ ((notice f s.start,f.change.expected)::after)) s.last ∧
      after.length < f.links.length := by
  have arrived := run.arrived
  obtain ⟨_,step,jobs,steps,len⟩ := run
  obtain ⟨after,order,_⟩ := PromiseMethod.job_promises steps
  rw [arrived.queue] at order
  subst jobs
  refine ⟨after,?_,len⟩
  cases change : f.change with
  | indexed =>
    rw [change] at step
    rw [change] at steps
    rw [← Option.some.inj step] at steps
    exact steps
  | inherited hook =>
    rw [change] at step steps
    cases hook with
    | get =>
      rw [← Option.some.inj step] at steps
      exact steps
    | call =>
      have q := arrived.original
      rw [fromQueue,change] at q
      change s.start.world.tasks.queue = [_] at q
      refine Reactions.Runs.next (e := PromiseMethod.engine) (t := s.notified) (js := []) q ?_ steps
      · change PromiseMethod.engine.step s.start.world = some s.notified at step
        rw [Reactions.Engine.step] at step
        change (s.start.world.tasks.queue.head? >>= _) = _ at step
        rw [q] at step
        exact step

end JsProof.Test262.AsyncPromisePrototype
