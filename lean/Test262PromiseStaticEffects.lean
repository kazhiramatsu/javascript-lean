import Test262PromiseStaticOperation

/-!
Under a fresh resolver token and intact object prototypes the script creates exactly one promise, preserves every prior entry and schedules no jobs. Only any([]) and reject(...) add an unhandled rejection. Empty all and allSettled still read then on their fresh result array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open PromiseMethod (World Pair Tag)
open Async (Outcome)
open Values (Datum)

abbrev Tasks := Async.State Tag

def Method.answer (m : Method) (payload : Nat) (v : Datum) : Option Outcome :=
  match m with
  | .group .race | .withResolvers => none
  | .group .all | .group .allSettled => some (.fulfilled (.object payload))
  | .group .any => some (.rejected (.object payload))
  | .resolve => some (.fulfilled (.scalar v))
  | .reject => some (.rejected (.scalar v))

def update (s : Tasks) : Option Outcome → Tasks
  | none => s.alloc
  | some r => s.alloc.notify s.fresh [] r

def status : Option Outcome → Async.Promise Tag
  | none => .pending []
  | some r => .settled r

def rejected : Option Outcome → Bool
  | some (.rejected _) => true
  | _ => false

structure Changed (s : Tasks) (r : Option Outcome) (t : Tasks) : Prop where
  fresh : t.fresh = s.fresh+1
  latest : t.lookup s.fresh = some (status r)
  older : ∀ id, id < s.fresh → t.lookup id = s.lookup id
  queue : t.queue = s.queue
  unhandled : t.unhandled = if rejected r then s.fresh :: s.unhandled else s.unhandled

theorem update_correct (s : Tasks) (r : Option Outcome) : Changed s r (update s r) := by
  cases r with
  | none => exact ⟨rfl,s.allocated,s.alloc_preserves,rfl,rfl⟩
  | some x =>
    refine ⟨rfl,s.alloc.put_here _ _,?_,List.append_nil _,?_⟩
    · intro id old
      exact (s.alloc.notify_preserves _ id [] x (Nat.ne_of_gt old)).trans (s.alloc_preserves id old)
    · cases x <;> rfl

def Closed (w : World) : Prop := w.claimed.contains w.nextPair = false ∧ w.methods = []

theorem finish_primitive (w : World) (cap : Pair) (v : Datum)
    (unused : w.claimed.contains cap.token = false)
    (pending : w.tasks.lookup cap.dest = some (.pending [])) :
    ∃ t, w.attempt cap (.fulfilled (.scalar v)) = some t ∧
      t.tasks = w.tasks.notify cap.dest [] (.fulfilled (.scalar v)) := by
  let r := Outcome.fulfilled (.scalar v)
  rw [World.attempt,unused]
  change ∃ t, (w.claim cap r).finish cap.dest r = some t ∧ _
  have h := PromiseMethod.settled_now (s := w.claim cap r) (r := r) pending rfl
  exact ⟨_,h,rfl⟩

theorem finish_array (w : World) (cap : Pair) (payload : Nat)
    (unused : w.claimed.contains cap.token = false)
    (pending : w.tasks.lookup cap.dest = some (.pending [])) (clean : w.methods = []) :
    ∃ t, w.attempt cap (.fulfilled (.object payload)) = some t ∧
      t.tasks = w.tasks.notify cap.dest [] (.fulfilled (.object payload)) := by
  let r := Outcome.fulfilled (.object payload)
  let u := (w.claim cap r).log (.get (.object payload))
  have inherited : (w.claim cap r).getThen (.object payload) = .none := by
    change w.getThen _ = _
    unfold World.getThen
    rw [clean]
    rfl
  rw [PromiseMethod.get_after_claim unused rfl (by intro e; cases e)]
  unfold World.readThen
  dsimp only
  rw [inherited]
  have h := PromiseMethod.settled_now (s := u) (r := r) pending rfl
  exact ⟨_,h,rfl⟩

theorem finish_reject (w : World) (cap : Pair) (reason : Async.Value)
    (unused : w.claimed.contains cap.token = false)
    (pending : w.tasks.lookup cap.dest = some (.pending [])) :
    ∃ t, w.attempt cap (.rejected reason) = some t ∧
      t.tasks = w.tasks.notify cap.dest [] (.rejected reason) := by
  exact ⟨_,PromiseMethod.reject_now unused pending reason,rfl⟩

theorem Method.total (m : Method) (w : World) (v : Datum) (clean : Closed w) :
    ∃ t, m.execute w.fresh w.allocate v = some t ∧
      t.tasks = update w.tasks (m.answer w.nextObject v) := by
  cases m with
  | group op =>
    cases op with
    | all | allSettled => exact finish_array (reserve w.allocate) w.fresh w.nextObject clean.1 w.tasks.allocated clean.2
    | any => exact finish_reject (reserve w.allocate) w.fresh (.object w.nextObject) clean.1 w.tasks.allocated
    | race => exact ⟨_,rfl,rfl⟩
  | resolve => exact finish_primitive w.allocate w.fresh v clean.1 w.tasks.allocated
  | reject => exact finish_reject w.allocate w.fresh (.scalar v) clean.1 w.tasks.allocated
  | withResolvers => exact ⟨_,rfl,rfl⟩

theorem Method.effects {m : Method} {w t : World} {v : Datum} (clean : Closed w)
    (run : m.execute w.fresh w.allocate v = some t) :
    Changed w.tasks (m.answer w.nextObject v) t.tasks := by
  obtain ⟨u,endState,effect⟩ := m.total w v clean
  rw [run] at endState
  cases endState
  rw [effect]
  exact update_correct _ _

theorem Method.prior (m : Method) (s : PromiseTry.State) :
    (m.before s).world.tasks = s.world.tasks ∧
    (m.before s).world.fresh = s.world.fresh ∧
    (m.before s).trace = s.trace ∧
    (Closed s.world → Closed (m.before s).world) := by
  cases m <;> exact ⟨rfl,rfl,rfl,fun h => h⟩

def Request.answer (q : Request) (s : PromiseTry.State) :=
  q.method.answer (q.method.before s).world.nextObject q.input

variable {s : PromiseTry.State} {q : Request} {b : Reply}

theorem Invoked.changed (ok : Invoked s q b) (clean : Closed s.world) :
    Changed s.world.tasks (q.answer s) b.state.world.tasks := by
  obtain ⟨t,w,rfl,step,rfl⟩ := ok
  obtain ⟨tasks,_,_,pristine⟩ := q.method.prior s
  have h := Method.effects (pristine clean) step
  rw [tasks] at h
  exact h

theorem Invoked.creation (ok : Invoked s q b) :
    b.family = q.owner.family ∧ b.promise = s.world.tasks.fresh ∧
    b.members = q.method.record (q.method.before s).world.nextObject s.world.fresh ∧
    b.state.trace = s.trace ++ (q.owner.events (q.method.before s) ++ [.returned s.world.tasks.fresh]) := by
  obtain ⟨t,w,rfl,_,rfl⟩ := ok
  obtain ⟨_,cap,trace,_⟩ := q.method.prior s
  refine ⟨rfl,congrArg Pair.dest cap,congrArg (q.method.record (q.method.before s).world.nextObject) cap,?_⟩
  change (q.owner.allocate (q.method.before s)).trace ++ [.returned (q.method.before s).world.fresh.dest] = _
  rw [Owner.trace,trace,List.append_assoc,cap]
  rfl

end JsProof.Test262.PromiseStatic
