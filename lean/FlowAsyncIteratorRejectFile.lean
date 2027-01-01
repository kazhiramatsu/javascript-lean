import FlowAsyncIteratorRejectSend
import Test262AsyncIteratorReject
import FlowTraceFile

/-! Each asynchronous next-result must match its producing request.
The synchronous adapter instead checks the recorded throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorRejectComposition
open AsyncIteratorReject
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq require store_require)

open FromSyncComposition (settle)

def reply (src subject : Nat) (isAsync : Bool) (r : Async.Outcome) : Action :=
  if isAsync then require (r = .rejected (.testError (2*src))) (settle subject r)
  else .read fun s => fetch (s.answer src r) fun
    | .reject .testError => settle subject r
    | _ => .blocked "expected adapter rejection"

theorem reply_eq (s : World) (src subject : Nat) (isAsync : Bool) (r : Async.Outcome) :
    store (reply src subject isAsync r) s =
      AsyncIteratorReject.resume s src subject isAsync r := by
  cases isAsync with
  | true =>
    rw [reply,AsyncIteratorReject.resume,ite_eq_left rfl,ite_eq_left rfl,
      store_require,FromSyncComposition.settle_eq]
  | false =>
    rw [reply,AsyncIteratorReject.resume,ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true,store_read,store_fetch]
    cases s.answer src r with
    | none => rfl
    | some x =>
      cases x with
      | reject e =>
        cases e with
        | testError => exact FromSyncComposition.settle_eq _ _ _
        | _ => rfl
      | _ => rfl

def ops : FromAssertionComposition.Ops model :=
  ⟨launch,reply,.done (),launch_eq,reply_eq,fun _ => rfl⟩

def Trace (p : AsyncIteratorReject.Program) (t : World) : Prop :=
  FromAssertionComposition.Passed ops p.assertions t

theorem trace_iff (p : AsyncIteratorReject.Program) (t : World) : Trace p t ↔ Passed p t :=
  FromAssertionComposition.passed_iff ops

theorem check_iff {p : AsyncIteratorReject.Program} : p.both = true ↔ ∃ t, Trace p t :=
  AsyncIteratorReject.check_iff.trans (exists_congr fun t => (trace_iff p t).symm)

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorReject.Pass strict effective :=
  TraceFile.transport trace_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorReject.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorRejectComposition
