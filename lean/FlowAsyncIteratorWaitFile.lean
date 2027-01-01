import FlowAsyncIteratorWaitSchedule
import FlowTraceFile
import Test262AsyncIteratorWait

/-! The delayed-return program uses the same close rules and observer
as immediate rejection tests, with a different launch and job budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorWaitComposition
open AsyncIteratorWait
open AsyncIteratorClose (World Event Attempt)
open AsyncIteratorCloseComposition (Action ready launch react)
open AsyncIteratorReject.Assertion (Case)
open AsyncIteratorReject.Assertion (Constructor unit)
open Flow.Linear (store store_bind store_fetch store_then store_require
  store_read store_write store_test fetch require insist)
open FromSyncComposition (allocate on attach settle)

def Trace (p : AsyncIteratorWait.Program) (t : World) : Prop :=
  FromSyncComposition.Checked (FromAssertionComposition.handles (ops p)) (start p)
    (valid p) 64 initial t

theorem trace_iff (p : AsyncIteratorWait.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.checked_iff,start_eq]; rfl

theorem Trace.completion {p : AsyncIteratorWait.Program} {t : World} (run : Trace p t) :
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.extra.reports = [[]] ∧
    t.extra.approvals = [p.expected] ∧ t.extra.state.resumed = true ∧
    t.extra.state.observed = true ∧ t.extra.state.notified = true ∧ t.extra.state.closes = 1 :=
  AsyncIteratorWait.completion ((trace_iff _ _).mp run)

theorem check_iff {p : AsyncIteratorWait.Program} : p.both = true ↔ ∃ t, Trace p t :=
  AsyncIteratorWait.check_iff.trans (exists_congr fun t => (trace_iff p t).symm)

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorWait.Pass strict effective :=
  TraceFile.transport trace_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorWait.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorWaitComposition
