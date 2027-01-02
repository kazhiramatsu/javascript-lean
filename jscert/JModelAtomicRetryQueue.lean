import JModelAtomicRetryPool
import JModelAsyncWaitWake

/-!
Realize each pool path on concrete waiter lists while retaining arbitrary
extra state and unrelated queues. Only a successful single wake increments
the program counter. Count and identity are checked independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryQueue
open Test262 Test262.AtomicRetry
open Flow.Linear (Code machine insist)
open AsyncWaitInput (guard_iff)
open AtomicRetryPool (path_iff)
variable {S : Type} {base s t : AtomicNotify.State S} {m : Mode}
    {cs : List AtomicRetry.Command} {i n : Nat} {p q : Pool}

def send (m : Mode) (i : Nat) : Code (AtomicNotify.State S) Nat :=
  AsyncWaitWake.dispatch 0 (m.call i).1 (m.call i).2

theorem send_iff : Flow.Runs machine (send m i) s n t ↔ fire m i s = (n,t) :=
  AsyncWaitWake.dispatch_iff

def execute (m : Mode) : Nat → List AtomicRetry.Command → Code (AtomicNotify.State S) Unit
  | _,[] => .done ()
  | i,.park x::xs =>
    .read fun old => .write (register m x old) (execute m i xs)
  | i,.miss::xs =>
    (send m i).bind fun woke => insist (decide (woke = 0)) (execute m i xs)
  | i,.wake x::xs =>
    .read fun old => (send m i).bind fun woke =>
      insist (decide (woke = 1)) <| .read fun updated =>
        insist (decide (updated.events = old.events ++ [.wake x.id]))
          (execute m (i+1) xs)

theorem execute_iff : Flow.Runs machine (execute m i cs) s () t ↔ Actual m i s cs t := by
  induction cs generalizing i s with
  | nil =>
    rw [execute,Flow.Runs.done_iff]
    exact ⟨fun ⟨_,eq⟩ => eq ▸ .stop,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons c xs ih =>
    cases c with
    | park x =>
      rw [execute,Flow.Runs.read_iff,Flow.Runs.write_iff,ih]
      exact ⟨Actual.park,fun h => by cases h with | park rest => exact rest⟩
    | miss =>
      rw [execute,Flow.Runs.bind_iff]
      constructor
      · rintro ⟨woke,u,call,tail⟩
        obtain ⟨zero,next⟩ := guard_iff.mp tail
        cases of_decide_eq_true zero
        exact .miss (send_iff.mp call) (ih.mp next)
      · intro h
        cases h with
        | miss call next => exact ⟨0,_,send_iff.mpr call,guard_iff.mpr ⟨rfl,ih.mpr next⟩⟩
    | wake x =>
      rw [execute,Flow.Runs.read_iff,Flow.Runs.bind_iff]
      constructor
      · rintro ⟨woke,u,call,tail⟩
        obtain ⟨one,last⟩ := guard_iff.mp tail
        cases of_decide_eq_true one
        obtain ⟨logged,next⟩ := guard_iff.mp (Flow.Runs.read_iff.mp last)
        exact .wake (send_iff.mp call) (of_decide_eq_true logged) (ih.mp next)
      · intro h
        cases h with
        | wake call logged next =>
          exact ⟨1,_,send_iff.mpr call,guard_iff.mpr ⟨rfl,
            Flow.Runs.read_iff.mpr (guard_iff.mpr ⟨decide_eq_true logged,ih.mpr next⟩)⟩⟩

theorem realize (path : AtomicRetryPool.Path m p cs q) (frame : AtomicRetry.Frame base m p s) :
    ∃ t, Flow.Runs machine (execute m p.sentList.length cs) s () t ∧
      AtomicRetry.Frame base m q t := by
  obtain ⟨after,calls,post⟩ := (path_iff.mp path).actual frame
  exact ⟨after,execute_iff.mpr calls,post⟩

end JsProof.JSCert.Registered.AtomicRetryQueue
