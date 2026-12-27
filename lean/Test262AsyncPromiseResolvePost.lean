import Test262AsyncPromiseResolveDrain

/-!
Passes require an observed, settled outcome with the source-selected polarity, a successful observer and a single undefined host report. Empty queues alone cannot discharge the goal. The receipt postcondition applies to every assignment program, including repeated calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod
open Async (bind_some)

def finished (w : World) (id : Nat) : Option Async.Outcome :=
  match w.tasks.lookup id with
  | some (.settled out) => some out
  | _ => none

-- A rejected promise may carry a pending promise as an inert reason.
-- Even a losing reject call can receive such an argument. Unrelated
-- pending values and promises with outstanding listeners are excluded.
def permits (w : World) (c : Context) (id : Nat) : Bool :=
  match w.tasks.lookup id with
  | some (.settled _) => true
  | some (.pending []) => decide (w.read "thenable" = some (.promise id) ∧
      (c.receipt.map Receipt.requested = some (.rejected (.promise id)) ∨
       finished w c.cap.dest = some (.rejected (.promise id))))
  | _ => false

def Snapshot.observation (last : Snapshot) : Option Async.Outcome := do
  let c := last.info
  let w := last.world
  let r ← finished w c.cap.dest
  guard (decide (finished w c.inspect.watched = some r))
  guard (decide (c.inspect.reject = r.isRejection))
  guard (decide (.handler c.inspect.handler.dest r ∈ w.trace))
  guard (decide (finished w c.inspect.handler.dest = some Async.unitResult))
  return r

def Snapshot.complete (last : Snapshot) : Bool :=
  decide (last.world.verdict = .complete) &&
  decide (last.world.host.reports = [Async.undef]) &&
  (List.range last.world.tasks.fresh).all (permits last.world last.info) &&
  last.observation.isSome

def File.check (p : File) : Bool := p.run.any Snapshot.complete

structure File.Success (p : File) (last : Snapshot) : Prop where
  execution : ∃ first jobs, Execution p first jobs last ∧ jobs.length ≤ 64
  complete : last.complete = true

variable {p : File} {s : World} {jobs : List Job} {last : Snapshot}

theorem File.check_iff : p.check = true ↔ ∃ last, p.Success last := by
  unfold File.check File.run
  constructor
  · intro ok
    cases done : p.runWith 64 with
    | none => rw [done] at ok; cases ok
    | some final =>
      rw [done,Option.any_some] at ok
      exact ⟨final,runWith_iff.mp done,ok⟩
  · rintro ⟨final,execution,complete⟩
    rw [runWith_iff.mpr execution]
    exact complete

structure Observation (w : World) (c : Context) (r : Async.Outcome) : Prop where
  result : w.tasks.lookup c.cap.dest = some (.settled r)
  forwarded : w.tasks.lookup c.inspect.watched = some (.settled r)
  branch : c.inspect.reject = r.isRejection
  event : .handler c.inspect.handler.dest r ∈ w.trace
  exit : w.tasks.lookup c.inspect.handler.dest = some (.settled Async.unitResult)

theorem finished_iff {id : Nat} {r : Async.Outcome} :
    finished s id = some r ↔ s.tasks.lookup id = some (.settled r) := by
  unfold finished
  cases s.tasks.lookup id with
  | none => constructor <;> intro h <;> cases h
  | some state =>
    cases state with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

theorem observed (h : last.observation.isSome = true) :
    ∃ r, Observation last.world last.info r := by
  cases read : last.observation with
  | none => rw [read] at h; cases h
  | some r =>
    unfold Snapshot.observation at read
    obtain ⟨_,result,read⟩ := bind_some read
    obtain ⟨forwarded,read⟩ := AsyncPromiseIter.guardSome read
    obtain ⟨branch,read⟩ := AsyncPromiseIter.guardSome read
    obtain ⟨event,read⟩ := AsyncPromiseIter.guardSome read
    obtain ⟨exit,read⟩ := AsyncPromiseIter.guardSome read
    cases read
    exact ⟨r,finished_iff.mp result,finished_iff.mp (of_decide_eq_true forwarded),
      of_decide_eq_true branch,of_decide_eq_true event,finished_iff.mp (of_decide_eq_true exit)⟩

theorem allowed_slots {ids : List Nat} {c : Context} (ok : ids.all (permits s c) = true) :
    ∀ id ∈ ids, (∃ r, s.tasks.lookup id = some (.settled r)) ∨
      s.tasks.lookup id = some (.pending []) ∧ s.read "thenable" = some (.promise id) ∧
        (c.receipt.map Receipt.requested = some (.rejected (.promise id)) ∨
          finished s c.cap.dest = some (.rejected (.promise id))) := by
  induction ids with
  | nil => exact fun _ h => nomatch h
  | cons id ids ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro k member
    cases member with
    | tail _ more => exact ih ok.2 _ more
    | head =>
      have valid := ok.1
      unfold permits at valid
      cases slot : s.tasks.lookup id with
      | none => rw [slot] at valid; cases valid
      | some state =>
        cases state with
        | settled r => exact .inl ⟨r,rfl⟩
        | pending ks =>
          rw [slot] at valid
          cases ks with
          | nil => exact .inr ⟨rfl,of_decide_eq_true valid⟩
          | cons => cases valid

-- The resolver was called, the write stored undefined, and the result
-- survived all remaining synchronous steps and queued jobs. A call
-- which queued assimilation can be committed before being settled.
structure Written (last : Snapshot) (r : Receipt) : Prop where
  read : last.info.receipt = some r
  assigned : ∃ input req, Segment {} input ∧ Assigned input last.info.cap req r
  value : r.returned = Async.undef
  readback : r.written.read "returnValue" = some Async.undef
  remaining : Delta r.exited.record last.world.record
  winner : wins last.info.cap.token last.world.trace = 1
  laterIgnored : ∀ later, resolver last.world last.info.cap later = some (Async.undef,last.world)

theorem Execution.assignment {name : String} {timing : Timing} {expected : Values.Datum}
    {o : Watch} (exec : Execution p s jobs last)
    (source : p.entry = .assigned name timing expected o) :
    ∃ r, Written last r ∧ ∃ added, jobs = r.exited.tasks.queue ++ added ∧
      Async.Change r.exited.tasks last.world.tasks added := by
  have setup := launched exec.start
  rw [source] at setup
  obtain ⟨input,call,r,read,start,assigned,after⟩ := setup
  have remaining := after.effects.trans exec.effects
  have committedNow : last.world.claimed.contains last.info.cap.token = true :=
    remaining.kept assigned.readback.2.2.2
  have claim : wins last.info.cap.token last.world.trace = 1 := by
    rw [(exec.measured.2 _).1,used,committedNow]
    rfl
  obtain ⟨a,q,delta⟩ := after.tasks
  obtain ⟨b,q',delta'⟩ := exec.changes
  refine ⟨r,⟨read,⟨input,call,start,assigned⟩,assigned.returned,assigned.readback.1,remaining,
    claim,assigned.retained remaining⟩,a ++ b,?_,delta.trans delta'⟩
  rw [q',q,List.append_assoc]
  rfl

structure File.Post (p : File) (last : Snapshot) : Prop where
  accepted : PromiseMethod.Accepted last.world
  once : last.world.host.reports = [Async.undef]
  notifications : Async.GoodEvents last.world.host.trace
  slots : ∀ id ∈ List.range last.world.tasks.fresh,
    (∃ r, last.world.tasks.lookup id = some (.settled r)) ∨
    last.world.tasks.lookup id = some (.pending []) ∧
      last.world.read "thenable" = some (.promise id) ∧
      (last.info.receipt.map Receipt.requested = some (.rejected (.promise id)) ∨
        finished last.world last.info.cap.dest = some (.rejected (.promise id)))
  inspected : ∃ r, Observation last.world last.info r
  unique : Measured last.world
  trace : ∃ first jobs, Execution p first jobs last ∧
    (∀ n, p.runWith n = some last ↔ jobs.length ≤ n) ∧
    (∀ {name timing expected watch}, p.entry = .assigned name timing expected watch →
      ∃ r, Written last r ∧ ∃ added, jobs = r.exited.tasks.queue ++ added ∧
        Async.Change r.exited.tasks last.world.tasks added)

theorem File.Success.post (good : p.Success last) : p.Post last := by
  obtain ⟨⟨first,history,exec,_⟩,done⟩ := good
  unfold Snapshot.complete at done
  obtain ⟨done,seen⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,all⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨accepted,once⟩ := Bool.and_eq_true_iff.mp done
  have pass := last.world.verdict_iff.mp (of_decide_eq_true accepted)
  obtain ⟨reports,checks⟩ := Async.Effects.observed exec.from_empty.host
  obtain ⟨_,_,_,clear,v,called,success⟩ := pass.2
  exact ⟨pass,of_decide_eq_true once,⟨Async.no_failed_check (checks.symm.trans clear),
    v,reports.symm.trans called,success⟩,allowed_slots all,observed seen,exec.measured,
    first,history,exec,exec.replay,exec.assignment⟩

end JsProof.Test262.AsyncPromiseResolve
