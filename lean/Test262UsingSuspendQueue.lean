import Test262UsingSuspendInput

/-!
Every resolver is a captured pair of a native function identity and a promise slot. Each await observes the actual promise held in the named binding. Resolving a latch only schedules the resume job. It cannot resume the other activation on the current stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSuspend
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourcePromise (save success)
open ResourceEffect (ref)
abbrev Jobs := Async.State Nat
def jobs (f : Frame) : Jobs := f.heap.extra.store.jobs
def store (f : Frame) (s : Jobs) : Frame := {f with heap:=save f.heap s}

def subscribe (slot task : Nat) (f : Frame) : Option Frame := do
  let some (.pending []) := (jobs f).lookup slot | none
  return store f (← (jobs f).subscribe slot task)

def Subscribed (slot task : Nat) (f t : Frame) : Prop :=
  (jobs f).lookup slot = some (.pending []) ∧
  (jobs t).lookup slot = some (.pending [task]) ∧
  (jobs t).queue = (jobs f).queue ∧ t.heap.nodes = f.heap.nodes ∧
  t = store f ((jobs f).put slot (.pending [task]))

theorem subscribed {slot task f t} (ok : subscribe slot task f = some t) :
    Subscribed slot task f t := by
  rw [subscribe] at ok
  cases slotState : (jobs f).lookup slot <;> rw [slotState] at ok
  · cases ok
  case some x =>
    cases x with
    | settled => cases ok
    | pending waits =>
      cases waits with
      | cons => cases ok
      | nil =>
        have added := Async.State.subscribe_pending slotState task
        simp only [added] at ok
        cases ok
        exact ⟨slotState,Async.State.put_here ..,rfl,rfl,rfl⟩

def wait (name : String) (slot task : Nat) (f : Frame) : Option Frame := do
  let id ← ref f.env f.heap name
  guard (f.heap.extra.store.promise id = some slot)
  subscribe slot task f

def Waiting (name : String) (slot task : Nat) (f u : Frame) : Prop :=
  ∃ id, ref f.env f.heap name = some id ∧
    f.heap.extra.store.promise id = some slot ∧ Subscribed slot task f u

theorem waiting {name slot task f u} (ok : wait name slot task f = some u) :
    Waiting name slot task f u := by
  obtain ⟨id,got,rest⟩ := unpack ok
  obtain ⟨_,target,last⟩ := unpack rest
  exact ⟨id,got,gate.mp target,subscribed last⟩

def resolve (slot task : Nat) (f : Frame) : Option Frame := do
  let some (.pending [observed]) := (jobs f).lookup slot | none
  guard (observed = task)
  return store f (← (jobs f).settle slot success)

def Resolved (slot task : Nat) (f t : Frame) : Prop :=
  (jobs f).lookup slot = some (.pending [task]) ∧
  (jobs t).lookup slot = some (.settled success) ∧
  (jobs t).queue = List.append (jobs f).queue [(task,success)] ∧
  t.heap.nodes = f.heap.nodes ∧ t = store f ((jobs f).notify slot [task] success)

theorem resolved {slot task f t} (ok : resolve slot task f = some t) :
    Resolved slot task f t := by
  rw [resolve] at ok
  cases hit : (jobs f).lookup slot <;> rw [hit] at ok
  · cases ok
  case some x =>
    cases x with
    | settled => cases ok
    | pending waits =>
      cases waits with
      | nil => cases ok
      | cons obs more =>
        cases more with
        | cons => cases ok
        | nil =>
          obtain ⟨_,match_,rest⟩ := unpack ok
          cases (show obs = task from gate.mp match_)
          obtain ⟨s,notify,last⟩ := unpack rest
          rw [Async.State.settle_pending hit success rfl] at notify
          cases notify
          cases last
          exact ⟨hit,Async.State.put_here ..,rfl,rfl,rfl⟩

def invoke (r : Resolver) (f : Frame) : Option Frame := do
  guard (ref f.env f.heap r.names.release = some r.fn)
  guard (ResourceStack.callable f.heap r.fn)
  resolve r.slot r.names.task f

def Invoked (r : Resolver) (f t : Frame) : Prop :=
  ref f.env f.heap r.names.release = some r.fn ∧ ResourceStack.callable f.heap r.fn = true ∧
    Resolved r.slot r.names.task f t

theorem invoked {r f t} (ok : invoke r f = some t) : Invoked r f t := by
  obtain ⟨_,name,rest⟩ := unpack ok
  obtain ⟨_,call,last⟩ := unpack rest
  exact ⟨gate.mp name,gate.mp call,resolved last⟩

def pop (task : Nat) (f : Frame) : Option Frame := do
  guard ((jobs f).queue = [(task,success)])
  return store f {(jobs f) with queue:=[]}

def Head (task : Nat) (f t : Frame) : Prop :=
  (jobs f).queue = [(task,success)] ∧ t = store f {(jobs f) with queue:=[]}

theorem head {task f t} (ok : pop task f = some t) : Head task f t := by
  obtain ⟨_,hit,last⟩ := unpack ok
  cases last
  exact ⟨gate.mp hit,rfl⟩

end JsProof.Test262.UsingSuspend
