import FlowAsyncPromiseCapabilityDispatch
import Test262AsyncPromiseCapability
import FlowTraceFile

/-!
Check each expected promise slot, the report and the host verdict.
The resulting trace includes the synchronous capability program and
the actual ordered job list, including any work queued by a job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseCapabilityComposition
open AsyncPromiseCapability hiding Flow
open PromiseMethod (Pair World Job)
open Flow.Linear (Code effect store fetch insist expansion)
open Flow.Linear.Builder (Fragment)
open Async (Outcome)


def cells (i : Nat) : List Cell → List (World → Bool)
  | [] => [fun w => i == w.tasks.fresh]
  | c :: cs => (fun w => decide (cell w i = some c)) :: cells (i+1) cs

theorem cells_eq (w : World) (i : Nat) (cs : List Cell) :
    (cells i cs).all (· w) = ledger w i cs := by
  induction cs generalizing i with
  | nil => rw [cells,List.all_cons,List.all_nil,Bool.and_true]; rfl
  | cons c cs ih => rw [cells,List.all_cons,ih]; rfl

def checks (f : File) (_ : Ready) (_ : World) (_ : List Job) : List (World → Bool) :=
  cells 0 f.layout ++
    [fun w => decide (w.host.reports = [Async.undef]),fun w => decide (w.verdict = .complete)]

theorem checks_eq (f : File) (s : World) (js : List Job) (last : Snapshot) :
    (checks f last.ready s js).all (· last.world) = f.complete last := by
  simp only [checks,List.all_append,cells_eq,List.all_cons,List.all_nil,Bool.and_true,
    File.complete,Bool.and_assoc]

def Trace (f : File) (t : Snapshot) :=
  ∃ js, LinearJobs.Launch.Checked (start f) (processor f) (fun _ _ => 2) (checks f)
    {} t.ready t.ready.state.world js t.world

theorem trace_iff (f : File) (t : Snapshot) : Trace f t ↔ f.Success t := by
  constructor
  · rintro ⟨js,h⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,start_iff] at h
    exact ⟨⟨h.1.1,js,h.1.2⟩,h.2⟩
  · rintro ⟨⟨go,js,steps,le⟩,ok⟩
    refine ⟨js,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,start_iff]
    exact ⟨⟨go,steps,le⟩,ok⟩

theorem Trace.order {f : File} {t : Snapshot} (run : Trace f t) :
    Flow.VM.Trace expansion (Flow.VM.start (program f).code {})
      (Flow.VM.start (.done t.ready.target) t.ready.state) ∧
    ∃ tail, Reactions.Runs f.engine t.ready.state.world (schedule f ++ tail) t.world ∧
      (schedule f ++ tail).length ≤ 2 ∧
      Async.Change t.ready.state.world.tasks t.world.tasks tail := by
  have actual := ((trace_iff ..).mp run).1
  exact ⟨launch_iff.mpr actual.1,actual.order⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncPromiseCapability.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace f last ∧ f.Post last :=
  TraceFile.Pass.post file (fun _ _ h => ((trace_iff ..).mp h).post)

end JsProof.Test262.AsyncPromiseCapabilityComposition
