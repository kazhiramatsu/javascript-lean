import Test262AsyncGeneratorQueueResume

/-!
Two Await reactions suffice for a single request. The bound counts a potential resumed throw even for an initially scalar yield. It assumes no settlement of the external promise and applies to either channel whenever a reaction is delivered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
def Continuation.rank : Continuation → Nat
  | .finish => 1
  | .unwrap _ => 2
  | .yielding (.body _) => 2
  | .yielding _ => 1

def Command.rank : Command → Nat
  | .answer .. => 0
  | .pause _ k => k.rank

theorem Continuation.bound (k : Continuation) : k.rank ≤ 2 := by
  cases k with
  | yielding c => cases c <;> exact Nat.le_of_ble_eq_true rfl
  | unwrap | finish => exact Nat.le_of_ble_eq_true rfl

theorem Command.bound (command : Command) : command.rank ≤ 2 := by
  cases command with
  | answer => exact Nat.zero_le _
  | pause source k => exact k.bound

theorem handled_bound (id : Nat) (handler : Cleanup) (out : Exit) :
    (handle id handler out).command.rank < 2 := by
  cases handler with
  | recover result =>
    cases out with
    | ret => exact Nat.zero_lt_succ 1
    | raise e =>
      rw [handle]
      cases e.same (.object 0)
      · exact Nat.zero_lt_succ 1
      · exact Nat.lt_succ_self 1
  | yielding | returning => exact Nat.lt_succ_self 1
  | propagate | throwing => exact Nat.zero_lt_succ 1

theorem resume_decreases (id : Nat) (k : Continuation) (r : Async.Outcome) :
    (resume id k r).command.rank < k.rank := by
  cases k with
  | finish => exact Nat.lt_succ_self 0
  | unwrap h => exact handled_bound _ _ _
  | yielding c =>
    cases r with
    | fulfilled =>
      cases c with
      | body => exact Nat.zero_lt_succ 1
      | start | cleanup | completed => exact Nat.lt_succ_self 0
    | rejected e =>
      cases c with
      | body h => exact handled_bound _ _ _
      | start | cleanup | completed => exact Nat.lt_succ_self 0

end JsProof.Test262.AsyncGeneratorQueue
