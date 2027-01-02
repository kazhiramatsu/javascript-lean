import JModelAsyncWaitDelivery
import JModelAsyncWaitWake
import Test262AsyncAtomicDeadline

/-!
Execute the caller's tasks in order. A timeout firing on a cleared
key is silent. A live timer could win before notification, but that
interleaving is excluded by the initiating job's run-to-completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitSchedule
open Test262 Test262.AsyncAtomicDeadline
open AsyncAtomicImmediate (Assertion ResultLog)
open AsyncAtomicNotify (WaitState)
open Flow.Linear (Code machine effect store)
open Objects.Assign (bind_some_iff)
variable {S : Type} {s t : AsyncAtomicDeadline.State S} {caller key : Nat} {xs : List Task}
  {checks : List Assertion}

def signal (s : AsyncAtomicImmediate.Ledger) : Option ResultLog :=
  (effect AsyncWaitReport.emit s).map fun pair => ⟨pair.2,pair.1⟩

theorem signal_eq (ledger : AsyncAtomicImmediate.Ledger) :
    signal ledger = AsyncAtomicImmediate.signal ledger := by
  cases run : effect AsyncWaitReport.emit ledger with
  | none =>
    rw [signal,run]
    cases sent : AsyncAtomicImmediate.signal ledger with
    | none => rfl
    | some out =>
      have eq := Flow.Linear.runs_iff.mp (AsyncWaitReport.emit_iff.mpr sent)
      rw [run] at eq
      cases eq
  | some pair =>
    rw [signal,run,Option.map_some]
    exact (AsyncWaitReport.emit_iff.mp (Flow.Linear.runs_iff.mpr run)).symm

theorem check_eq (ledger : AsyncAtomicImmediate.Ledger) (checks : List Assertion) :
    store (AsyncWaitResolve.inspect checks) ledger = AsyncAtomicNotify.direct ledger checks := by
  cases ok : AsyncAtomicNotify.direct ledger checks with
  | some t => exact Flow.Linear.store_iff.mp (AsyncWaitResolve.inspect_iff.mpr ok)
  | none =>
    cases ran : store (AsyncWaitResolve.inspect checks) ledger with
    | none => rfl
    | some t =>
      have eq := AsyncWaitResolve.inspect_iff.mp (Flow.Linear.store_iff.mpr ran)
      rw [ok] at eq
      cases eq

def take (caller key : Nat) (checks : List Assertion) (s : AsyncAtomicDeadline.State S) :
    Task → Option (AsyncAtomicDeadline.State S)
  | .timeout => (expire caller key s.waiters).map fun w => {s with waiters := w}
  | .check => (store (AsyncWaitResolve.inspect checks) s.ledger).map fun l => {s with ledger := l}
  | .done => (signal s.ledger).map fun out =>
    {s with ledger := out.ledger, calls := s.calls ++ out.reports.map reported}

theorem step (caller key : Nat) (checks : List Assertion) (x : Task) (xs : List Task)
    (s : AsyncAtomicDeadline.State S) :
    drain caller key checks (x::xs) s =
    (take caller key checks s x).bind (drain caller key checks xs) := by
  cases x with
  | timeout =>
    rw [drain,take]
    cases expire caller key s.waiters <;> rfl
  | check =>
    rw [drain,take,check_eq]
    cases AsyncAtomicNotify.direct s.ledger checks <;> rfl
  | done =>
    rw [drain,take,signal_eq]
    cases AsyncAtomicImmediate.signal s.ledger <;> rfl

def script (caller key : Nat) (checks : List Assertion) (xs : List Task) :
    Code (AsyncAtomicDeadline.State S) Unit :=
  Flow.Series.compile (fun x => SourceQueue.update fun s => take caller key checks s x) xs

theorem script_iff : Flow.Runs machine (script caller key checks xs) s () t ↔
    drain caller key checks xs s = some t := by
  induction xs generalizing s with
  | nil => rw [script,Flow.Series.empty,drain,Option.some.injEq]
  | cons x xs ih =>
    rw [script,Flow.Series.cons,step]
    constructor
    · rintro ⟨u,one,more⟩
      exact bind_some_iff.mpr ⟨u,SourceQueue.update_iff.mp one,ih.mp more⟩
    · intro h
      obtain ⟨u,one,more⟩ := bind_some_iff.mp h
      exact ⟨u,SourceQueue.update_iff.mpr one,ih.mpr more⟩

theorem silent (clear : s.waiters.waiting key = []) :
    Flow.Runs machine (script caller key checks xs) s () t ↔
    Flow.Runs machine (script caller key checks (actions xs)) s () t := by
  rw [script_iff,script_iff,invisible caller key checks xs s clear]

end JsProof.JSCert.Registered.AsyncWaitSchedule
