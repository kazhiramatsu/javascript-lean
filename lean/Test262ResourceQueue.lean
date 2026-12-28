import Test262ResourceRealm
import ObjectResourceSuspend

/-! A restricted promise job machine for resource disposal. Jobs
are stored in the shared FIFO. Subscribing to a settled promise
enqueues the reaction, while a pending promise stores the reaction.
The reactions that resolve Promise.all retain their input indices. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.ResourceQueue
open ResourcePromise (World)
open Objects
open Values (Text)

inductive Task where
  | complete (result : Nat)
  | zero (result : Nat)
  | push (result : Nat) (label : Text)
  | collect (result index : Nat)
  | forward (target unused : Nat)
  | adopt (source target : Nat)
  | checkType (constructor result : Nat)
  | dispose (out : Nat)
  | relay (out : Nat)
  | pair (out index unused : Nat)
  | observe
  deriving Repr, DecidableEq, Lean.ToExpr

structure State where
  world : World
  handlers : List Task := []
  executed : List Task := []
  sequence : List Text := []
  indices : List Nat := []
  finished : Option Async.Outcome := none

def State.jobs (s : State) := s.world.extra.store.jobs

def State.save (s : State) (j : Async.State Nat) : State :=
  {s with world := ResourcePromise.save s.world j}

def promise (s : State) : Nat × State :=
  let (_,t) := ResourcePromise.fresh 11 s.world
  (s.jobs.fresh,{s with world := t})

def settle (s : State) (i : Nat) (r := ResourcePromise.success) : Option State :=
  (s.jobs.settle i r).map s.save

def subscribe (s : State) (i : Nat) (task : Task) : Option State := do
  let j ← s.jobs.subscribe i s.handlers.length
  return {s.save j with handlers := s.handlers ++ [task]}

theorem queued {s : State} {i r} (ready : s.jobs.lookup i = some (.settled r)) (task : Task) :
    ∃ t, subscribe s i task = some t ∧ t.jobs.queue = s.jobs.queue ++ [(s.handlers.length,r)] ∧
      t.handlers = s.handlers ++ [task] ∧ t.executed = s.executed ∧ t.sequence = s.sequence := by
  rw [subscribe,Async.State.subscribe_settled ready]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem pending {s : State} {i ks} (openSlot : s.jobs.lookup i = some (.pending ks)) (task : Task) :
    ∃ t, subscribe s i task = some t ∧ t.jobs.queue = s.jobs.queue ∧
      t.jobs.lookup i = some (.pending (ks ++ [s.handlers.length])) ∧ t.executed = s.executed := by
  rw [subscribe,Async.State.subscribe_pending openSlot]
  exact ⟨_,rfl,rfl,Async.State.put_here ..,rfl⟩

def resolved (s : State) : Option (Nat × State) := do
  let (i,s) := promise s
  return (i,← settle s i)

def thenDo (s : State) (id : Nat) (task : Nat → Task) : Option (Nat × State) := do
  let (result,t) := promise s
  return (result,← subscribe t id (task result))

def collectOne (s : State) (r : Async.Outcome) (id index size : Nat) : Option State := do
  guard (r = ResourcePromise.success ∧ index < size ∧ !s.indices.contains index)
  let t := {s with indices := index :: s.indices}
  if t.indices.length = size then
    -- The fulfillment values are undefined. Only the identity of the
    -- aggregate result is visible to the continuation.
    let (i,h) := t.world.allocate {}
    settle {t with world := h} id (.fulfilled (.object i))
  else return t

def dispatch (s : State) (r : Async.Outcome) : Task → Option State
  | .forward target unused => do
    -- Either resolving function returns undefined to its own .then.
    settle (← settle s target r) unused
  | .adopt source target => do
    guard (r = ResourcePromise.success)
    let (unused,t) := promise s
    subscribe t source (.forward target unused)
  | .checkType ctor result => do
    let .rejected (.object e) := r | none
    guard (ResourceStack.load .async s.world e "constructor" = some (.object ctor))
    settle s result
  | .observe => do
    guard s.finished.isNone
    return {s with finished := some r}
  | .complete id => do
    guard (r = ResourcePromise.success)
    settle s id
  | .zero id => do
    guard (!r.isRejection)
    settle s id (.fulfilled (.scalar (.number .posZero)))
  | .push id label => do
    guard (!r.isRejection)
    settle {s with sequence := s.sequence ++ [label]} id
  | .collect id index => collectOne s r id index 3
  | .pair id index unused => do
    settle (← collectOne s r id index 2) unused
  | .relay out => settle s out r
  -- Only the disposal machine holds a cursor. It takes this case
  -- itself. The ordinary job executor cannot skip a continuation.
  | .dispose _ => none

def handler : List Task → Nat → Option Task
  | [],_ => none
  | a :: _,0 => some a
  | _ :: rest,n+1 => handler rest n

theorem installed (xs : List Task) (task : Task) :
    handler (xs ++ [task]) xs.length = some task := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

def step (s : State) : Option State := do
  let (ix,r) :: tail := s.jobs.queue | none
  let task ← handler s.handlers ix
  let t := s.save {s.jobs with queue := tail}
  dispatch {t with executed := s.executed ++ [task]} r task

inductive Executes (s : State) (t : State) : Prop where
  | head : s.jobs.queue = (ix,r) :: tail → handler s.handlers ix = some task →
      dispatch {s.save {s.jobs with queue := tail} with executed := s.executed ++ [task]} r task =
        some t → Executes s t

theorem step_iff {s t} : step s = some t ↔ Executes s t := by
  constructor
  · intro ok
    cases eq : s.jobs.queue with
    | nil => rw [step,eq] at ok; cases ok
    | cons j tail =>
      obtain ⟨i,r⟩ := j
      rw [step,eq] at ok
      obtain ⟨task,get,last⟩ := Assign.bind_some_iff.mp ok
      exact .head eq get last
  · rintro ⟨head,get,last⟩
    rw [step,head]
    simp only [get,Option.bind_eq_bind,Option.bind_some]
    exact last

def run : Nat → State → Option State
  | 0,s => if s.jobs.queue.isEmpty then some s else none
  | n+1,s => if s.jobs.queue.isEmpty then some s else (step s).bind (run n)

inductive Drained : State → State → Prop where
  | empty : s.jobs.queue = [] → Drained s s
  | next : Executes s u → Drained u t → Drained s t

theorem drained {s t : State} {n} (ok : run n s = some t) : Drained s t := by
  induction n generalizing s with
  | zero =>
    cases q : s.jobs.queue <;> rw [run,q] at ok <;> cases ok
    exact .empty q
  | succ n ih =>
    cases q : s.jobs.queue with
    | nil => rw [run,q] at ok; cases ok; exact .empty q
    | cons a rest =>
      rw [run,q] at ok
      obtain ⟨u,one,last⟩ := Assign.bind_some_iff.mp ok
      exact .next (step_iff.mp one) (ih last)

end JsProof.Test262.ResourceQueue
