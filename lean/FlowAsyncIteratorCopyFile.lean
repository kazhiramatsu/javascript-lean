import FlowAsyncIteratorCopyEdits
import FlowTraceFile
import Test262AsyncIteratorCopy

/-! A single file trace covers route capture, the first request, the
synchronous edits, user comparison and FIFO delivery. The profile fixes
the order of the two harness includes independently of the mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCopyComposition
open AsyncIteratorCopy
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

def reader (p : AsyncIteratorCopy.Program) : FromArrayComposition.Reader ClientState where
  finish := AsyncIteratorCopy.finish
  write := writeNext
  matchesResult s := !s.extra.compared && check s p.expected
  mark s := {s with extra := {s.extra with compared := true}}
  report s := {s with extra := {s.extra with calls := s.extra.calls ++ [[]]}}

def ops (p : AsyncIteratorCopy.Program) : FromArrayComposition.Ops (reader p) :=
  ⟨finish,write,finish_eq,write_eq⟩

theorem handles (p : AsyncIteratorCopy.Program) :
    FromSyncComposition.Handles (FromArrayComposition.dispatch (ops p)) (handle p.expected) := by
  intro s src dst action out
  rw [FromArrayComposition.handles]
  cases action <;> rfl

def launch (p : AsyncIteratorCopy.Program) : Action :=
  (pull 0).bind fun _ => (edits p.edits).bind fun _ =>
    FromSyncComposition.notify 0 1 .compare .notify

theorem launch_eq (p : AsyncIteratorCopy.Program) :
    FromSyncComposition.launchWith (prepare p.input) start (launch p) = p.launch := by
  rw [FromSyncComposition.launchWith,prepare_eq,launch,Program.launch]
  apply continue_eq; intro
  apply store_after (pull_eq _ _); intro
  apply store_after (edits_eq _ _); intro
  exact FromSyncComposition.notify_eq _ _ _ _ _ (listen := listen)
    (fun _ _ _ _ => FromSyncComposition.on_eq ..)

def Trace (p : AsyncIteratorCopy.Program) (t : World) :=
  FromSyncComposition.Prepared (handles p) (prepare p.input) start (launch p) (valid p) 80 t

theorem trace_iff (p : AsyncIteratorCopy.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.prepared_iff,launch_eq]; rfl

theorem Trace.before_jobs {p : AsyncIteratorCopy.Program} {t : World} (run : Trace p t) :
    ∃ r s u, p.input.start = some r ∧ Flow.Runs Flow.Linear.machine (pull 0) (start r) () s ∧
      Changed s p.edits u ∧ u.tasks = s.tasks ∧ u.active = s.active ∧ u.answers = s.answers := by
  obtain ⟨r,_,_,ready,first,_⟩ := FromSyncComposition.Prepared.setup run
  rw [prepare_eq] at ready
  obtain ⟨_,s,read,rest⟩ := Flow.Runs.bind_iff.mp first
  obtain ⟨_,u,edited,_⟩ := Flow.Runs.bind_iff.mp rest
  have changed : Changed s p.edits u := Flow.VM.execution_iff.mpr edited
  exact ⟨r,s,u,ready,read,changed,changed.frame.1,changed.frame.2.1,changed.frame.2.2.1⟩

def Response (reversed : Bool) (p : AsyncIteratorCopy.Program) (t : World) :=
  p.reversed = reversed ∧ Trace p t

theorem check_iff {reversed : Bool} {p : AsyncIteratorCopy.Program} :
    verify reversed p = true ↔ ∃ t, Response reversed p t := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,AsyncIteratorCopy.check_iff]
  constructor
  · rintro ⟨h,t,proof⟩; exact ⟨t,h,(trace_iff p t).mpr proof⟩
  · rintro ⟨t,h,proof⟩; exact ⟨h,t,(trace_iff p t).mp proof⟩

def Pass (reversed : Bool) := TraceFile.Pass lexAll parse (Response reversed)

theorem pass_iff {reversed strict : Bool} {effective : String} :
    Pass reversed strict effective ↔ AsyncIteratorCopy.Pass reversed strict effective :=
  TraceFile.transport fun p t => and_congr_right fun _ => trace_iff p t

theorem passBoth {src header body : String} {ts : Tokens}
    {p : AsyncIteratorCopy.Program} {reversed : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify reversed p = true) (strict : Bool) :
    Pass reversed strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorCopyComposition
