import Test262PromiseExecutorRoute

/-!
A then test starts with exactly one pending native source in the shared async machine. Each successful species construction supplies an ordinary object with two empty callbacks. The row id names this reaction pair. Its insertion does not settle the source or enqueue a job. A subsequent diagnostic settlement exposes the precise registration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
structure Row where
  id : Nat
  result : Completion
  events : List Event
  checks : List Bool
  deriving Repr

def Row.registered (r : Row) : Bool :=
  match r.events with
  | [.register] => true
  | _ => false

theorem Row.registered_iff (r : Row) : r.registered = true ↔ r.events = [.register] := by
  unfold registered
  cases r.events with
  | nil => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | cons e es =>
    cases e <;> cases es <;> constructor <;> intro h <;> first | rfl | cases h

def registrations : List Row → List Nat
  | [] => []
  | r::rs => if r.registered then registrations rs ++ [r.id] else registrations rs

structure Session where
  rows : List Row := []
  tasks : Async.State Nat := {}
  deriving Repr

def start (pending : Bool) : Session :=
  if pending then { tasks := ({} : Async.State Nat).alloc } else {}

def Session.push (s : Session) (r : Row) : Option Session :=
  (if r.registered then s.tasks.subscribe 0 r.id else some s.tasks) >>= fun tasks =>
    some ⟨r::s.rows,tasks⟩

structure Invariant (pending : Bool) (s : Session) : Prop where
  queue : s.tasks.queue = []
  unhandled : s.tasks.unhandled = []
  fresh : s.tasks.fresh = if pending then 1 else 0
  slot : s.tasks.lookup 0 =
    if pending then some (.pending (registrations s.rows)) else none

theorem initial (pending : Bool) : Invariant pending (start pending) := by
  cases pending <;> constructor <;> rfl

variable {pending : Bool} {s t : Session} {r : Row}

theorem Session.pushed (h : s.push r = some t) :
    t.rows = r::s.rows ∧ (r.registered = false → t.tasks = s.tasks) := by
  unfold push at h
  obtain ⟨_,op,h⟩ := Async.bind_some h
  cases h
  refine ⟨rfl,?_⟩
  intro no
  rw [no] at op
  exact (Option.some.inj op).symm

theorem Invariant.step (inv : Invariant pending s) (h : s.push r = some t) :
    Invariant pending t := by
  have slot := inv.slot
  unfold Session.push at h
  cases e : r.registered with
  | false =>
    rw [e] at h
    cases h
    refine ⟨inv.queue,inv.unhandled,inv.fresh,?_⟩
    change s.tasks.lookup 0 =
      if pending then some (.pending (registrations (r::s.rows))) else none
    rw [registrations,e]
    exact slot
  | true =>
    rw [e] at h
    change (s.tasks.subscribe 0 r.id >>= fun tasks => some (Session.mk (r::s.rows) tasks)) =
      some t at h
    cases pending with
    | false =>
      change s.tasks.lookup 0 = none at slot
      unfold Async.State.subscribe at h
      rw [slot] at h
      cases h
    | true =>
      change s.tasks.lookup 0 = some (.pending (registrations s.rows)) at slot
      rw [Async.State.subscribe_pending slot] at h
      cases h
      refine ⟨inv.queue,inv.unhandled,inv.fresh,?_⟩
      change (s.tasks.put 0 (.pending (registrations s.rows ++ [r.id]))).lookup 0 =
        some (.pending (registrations (r::s.rows)))
      rw [Async.State.put_here,registrations,e]
      rfl

theorem Invariant.deliver (inv : Invariant true s) (r : Async.Outcome)
    (valid : r.supported = true) :
    (s.tasks.settle 0 r).map Async.State.queue = some (Async.jobs (registrations s.rows) r) := by
  have slot : s.tasks.lookup 0 = some (.pending (registrations s.rows)) := inv.slot
  rw [Async.State.settle_pending slot r valid]
  change some (s.tasks.queue ++ _) = _
  rw [inv.queue]
  rfl

end JsProof.Test262.PromiseExecutor
