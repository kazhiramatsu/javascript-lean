import FlowAsyncIteratorObservePull
import FlowTraceFile
import Test262AsyncIteratorObserve

/-! The two observations are made after all element writes. The result
and the event log have separate objects and exact array lengths. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorObserveComposition
open AsyncIteratorObserve
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open AsyncIteratorCopy (Handler delivered success)

def reader (p : AsyncIteratorObserve.Program) : FromArrayComposition.Reader ClientState where
  finish := AsyncIteratorObserve.finish
  write := AsyncIteratorObserve.write p.input
  matchesResult s := !s.extra.compared && check s p
  mark s := {s with extra := {s.extra with compared := true}}
  report s := {s with extra := {s.extra with calls := s.extra.calls ++ [[]]}}

def ops (p : AsyncIteratorObserve.Program) : FromArrayComposition.Ops (reader p) :=
  ⟨finish,write p.input,finish_eq,write_eq p.input⟩

theorem handles (p : AsyncIteratorObserve.Program) :
    FromSyncComposition.Handles (FromArrayComposition.dispatch (ops p)) (handle p) := by
  intro s src dst action out
  rw [FromArrayComposition.handles]
  cases action <;> rfl

def launch (p : AsyncIteratorObserve.Program) : Action :=
  (pull p.input 0).bind fun _ => FromSyncComposition.notify 0 1 .compare .notify

theorem launch_eq (p : AsyncIteratorObserve.Program) :
    FromSyncComposition.launchWith (prepare p.input) start (launch p) = p.launch := by
  rw [FromSyncComposition.launchWith,prepare_eq,launch,Program.launch]
  apply continue_eq; intro
  apply store_after (pull_eq _ _ _); intro
  exact FromSyncComposition.notify_eq _ _ _ _ _ (listen := listen)
    (fun _ _ _ _ => FromSyncComposition.on_eq ..)

def Trace (p : AsyncIteratorObserve.Program) (t : World) :=
  FromSyncComposition.Prepared (handles p) (prepare p.input) start (launch p) (valid p) 80 t

theorem trace_iff (p : AsyncIteratorObserve.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.prepared_iff,launch_eq]; rfl

theorem Trace.arrays {p : AsyncIteratorObserve.Program} {t : World} (run : Trace p t) :
    ArrayContents t.extra.ready.heap t.extra.ready.target p.expected ∧
    ArrayContents t.extra.ready.heap logId (p.events.map Datum.text) :=
  observed_arrays ((trace_iff _ _).mp run)

theorem check_iff {p : AsyncIteratorObserve.Program} : p.both = true ↔ ∃ t, Trace p t :=
  AsyncIteratorObserve.check_iff.trans (exists_congr fun t => (trace_iff p t).symm)

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorObserve.Pass strict effective :=
  TraceFile.transport trace_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorObserve.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorObserveComposition
