import FlowPromiseExecutorTrial
import FlowTraceFile
import Test262PromiseExecutor

/-!
Both successful and failed rows use the same VM. A pending source is
allocated before the first trial, and no jobs are consumed by attaching
the dependent reaction. A later settlement exposes the exact order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseExecutorComposition
open PromiseExecutor
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open Flow.Linear.Trials (run)

def program (f : File) : Code Session Bool :=
  .read fun _ => insist (!f.trials.isEmpty) <|
    (prepare f.pending).bind fun _ => run trial f.trials

def Verdict (f : File) (ok : Bool) (s : Session) :=
  Flow.VM.Trace expansion (Flow.VM.start (program f) {}) (Flow.VM.start (.done ok) s)

theorem verdict_iff {f : File} {ok : Bool} {s : Session} :
    Verdict f ok s ↔ f.trials.isEmpty = false ∧ f.run = some (ok,s) := by
  rw [Verdict,Flow.Linear.trace_iff,program,effect]
  cases f.trials.isEmpty with
  | true => constructor <;> intro h <;> first | cases h.1 | cases h
  | false =>
    rw [insist,ite_eq_left (show (!false) = true from rfl),Flow.Linear.resume,prepare_eq,and_iff_right rfl]
    exact (congrArg (· = some (ok,s)) (trials_eq f.trials (start f.pending))).to_iff

theorem first_failure {f : File} {t : Session} (failed : Verdict f false t) :
    ∃ before x after s, f.trials = before ++ x :: after ∧
      Execution (start f.pending) before s ∧ step s x = some (false,t) := by
  have stop : Flow.Linear.Trials.Trace trial f.trials (start f.pending) false t := by
    rw [Flow.Linear.Trials.trace_iff,trials_eq]
    exact (verdict_iff.mp failed).2
  obtain ⟨before,x,after,s,eq,passed,bad⟩ := Flow.Linear.Trials.first_failure stop
  rw [Flow.Linear.trace_iff,trial_eq] at bad
  exact ⟨before,x,after,s,eq,trials_iff.mp passed,bad⟩

def Trace (f : File) := Verdict f true

theorem trace_iff (f : File) (s : Session) :
    Trace f s ↔ f.Success s := by
  rw [Trace,verdict_iff,File.run,execute_iff]
  exact Iff.rfl

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ PromiseExecutor.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f s, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace f s ∧ f.Post s :=
  TraceFile.Pass.post file fun _ _ h => ((trace_iff ..).mp h).post

end JsProof.Test262.PromiseExecutorComposition
