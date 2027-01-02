import JModelAsyncWaitTimer

/-!
One live waiter at a time. For any admissible starting heap the
machine produces exactly the round-by-round trace, including calls
to user coercion hooks, releases and the worker's final settlement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitTimeout
open Test262 Test262.AsyncAtomicExpiry
open AsyncAtomicAgent (Ledger unit)
open AsyncAtomicNotify (WaitState)
open Flow.Linear (Code machine)
open Values (Text)
variable {S : Type} {s t : Thread S} {caller key : Nat} {args : List Arg}
  {texts : List Text} {w : WaitState S} {last : Ledger}

def calls (caller key : Nat) : List Arg → Code (Thread S) (List Text)
  | [] => .done []
  | arg :: rest => (AsyncWaitTimer.wait caller key arg).bind fun x =>
      (calls caller key rest).bind fun xs => .done (x::xs)

theorem projected (h : Chain caller key s args texts t) :
    Flow.Runs machine (calls caller key args) s texts t := by
  induction h with
  | empty => exact .done
  | report one _ ih =>
    exact Flow.Runs.bind_iff.mpr ⟨_,_,AsyncWaitTimer.run one,
      Flow.Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩

theorem calls_iff (valid : Valid s key) :
    Flow.Runs machine (calls caller key args) s texts t ↔ Chain caller key s args texts t := by
  constructor
  · intro h
    obtain ⟨_,ok,_⟩ := chain valid caller args
    obtain ⟨rfl,rfl⟩ := (AsyncWaitData.unique (projected ok)).mp h
    exact ok
  · exact projected

def Trace (caller key : Nat) (w : WaitState S) (args : List Arg) (texts : List Text)
    (t : Thread S) (last : Ledger) :=
  Flow.Runs machine (calls caller key args) (launch w) texts t ∧
  Flow.Runs machine (SourceQueue.update fun s => s.settle 0 unit) t.ledger () last

theorem trace_iff (clear : w.waiting key = []) :
    Trace caller key w args texts t last ↔ FinishedWorker caller key w args texts t last := by
  rw [Trace,calls_iff (launched clear),SourceQueue.update_iff]
  constructor
  · rintro ⟨h,settled⟩
    obtain ⟨_,_,ok⟩ := finishes clear caller args
    obtain ⟨rfl,rfl⟩ := ok.path.unique h
    cases Option.some.inj (ok.settled.symm.trans settled)
    exact ok
  · exact fun h => ⟨h.path,h.settled⟩

theorem completed (clear : w.waiting key = []) :
    (∃ t last, Trace caller key w args texts t last) ↔ Worker args texts := by
  constructor
  · rintro ⟨_,_,h⟩
    exact worker_iff.mpr ((trace_iff clear).mp h).path.result.1
  · intro all
    obtain ⟨u,l,ok⟩ := all S caller key w clear
    exact ⟨u,l,(trace_iff clear).mpr ok⟩

theorem post (clear : w.waiting key = []) (h : Trace caller key w args texts t last)
    (parent : Nat) (c : AtomicNotify.Count) :
    ∃ u, Flow.Runs machine (AsyncWaitWake.dispatch parent key c) t.slots 0 u ∧
      u.events = w.events ++ released 1 args ∧ u.extra = w.extra ∧
      (∀ k, u.waiting k = t.slots.waiting k) ∧
      t.realm.extra = history args ∧ last.queue = [] ∧ last.unhandled = [] := by
  have done := (trace_iff clear).mp h
  obtain ⟨zero,extra,events,queues⟩ := done.vacant parent c
  exact ⟨_,AsyncWaitWake.dispatch_iff.mpr (Prod.ext zero rfl),events,extra,queues,
    done.path.result.2.calls,done.empty,done.clean⟩

end JsProof.JSCert.Registered.AsyncWaitTimeout
