import Test262AsyncReturnedResponse

/-!
Each completed path retains the delivered scalar, every settled capability and the actual host events. A failed first comparison omits the second. Rejection of the assertion callback is observed by the same final handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values

def Verdict.answer : Verdict → Async.Value
  | .passed => Async.undef
  | _ => .testError 1

def Verdict.events : Verdict → List Async.Event
  | .passed => [.check true,.check true,.done Async.undef]
  | .badValue => [.check false,.done (.testError 1)]
  | .badCount => [.check true,.check false,.done (.testError 1)]

def Verdict.status : Verdict → Async.Verdict
  | .passed => .complete
  | _ => .assertion

def complete (relay : Bool) (fn : Closure) (v : Datum) (verdict : Verdict) : State :=
  (checked relay fn v verdict).native (terminalJob relay verdict)

theorem reported (relay : Bool) (fn : Closure) (expected count v : Datum) (verdict : Verdict) :
    Step (make relay fn expected count) (checked relay fn v verdict)
      (terminalJob relay verdict) (complete relay fn v verdict) := by
  refine ⟨(awaiting_host relay fn v verdict).2.1,?_⟩
  cases relay <;> cases verdict <;> rfl

def settledAll (s : Async.State PromiseMethod.Tag) : Nat → Bool
  | 0 => true
  | n+1 => match s.lookup n with
    | some (.settled _) => settledAll s n
    | _ => false

theorem settled_all {s : Async.State PromiseMethod.Tag} {n : Nat}
    (ok : settledAll s n = true) : ∀ id < n, ∃ r, s.lookup id = some (.settled r) := by
  induction n with
  | zero => intro id bad; exact False.elim (Nat.not_lt_zero id bad)
  | succ n ih =>
    rw [settledAll] at ok
    cases found : s.lookup n with
    | none => rw [found] at ok; cases ok
    | some a =>
      cases a with
      | pending ks => rw [found] at ok; cases ok
      | settled r =>
        rw [found] at ok
        intro id lt
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | earlier
        · cases eq; exact ⟨r,found⟩
        · exact ih ok id earlier

structure Delivery (s : State) (v : Datum) (relay : Bool) (verdict : Verdict) : Prop where
  idle : s.world.tasks.queue = []
  handled : s.world.tasks.unhandled = []
  calls : s.count = 1
  actual : s.result = some (.scalar v)
  observed : s.world.host.trace = verdict.events
  reports : s.world.host.reports = [verdict.answer]
  status : s.world.verdict = verdict.status
  result : s.world.tasks.lookup (target relay) = some (.settled (Async.Outcome.fulfilled (.scalar v)))
  terminal : s.world.tasks.lookup (target relay + 2) = some (.settled Async.unitResult)
  allocated : s.world.tasks.fresh = (if relay then 8 else 6)
  settled : settledAll s.world.tasks s.world.tasks.fresh = true

theorem terminal (relay : Bool) (fn : Closure) (v : Datum) (verdict : Verdict) :
    Delivery (complete relay fn v verdict) v relay verdict := by
  cases relay <;> cases verdict <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncReturned
