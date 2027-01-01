import FlowPromiseFlowTrial
import FlowTraceFile
import Test262PromiseFlow

/-!
An execution requires nonempty inputs and observations. The checkpoint
program retains all intermediate reports until the host status for
each one has been checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

theorem append {op : Comb} {tests : List Test} {xs ys : List Input} {rs : List Report} :
    Trials op tests (xs ++ ys) rs ↔
      ∃ first last, Trials op tests xs first ∧ Trials op tests ys last ∧ rs = first ++ last := by
  rw [← trials_iff,collect,Flow.Events.append]
  constructor
  · rintro ⟨a,⟨⟩,b,x,y,eq⟩
    exact ⟨a,b,trials_iff.mp x,trials_iff.mp y,eq⟩
  · rintro ⟨a,b,x,y,eq⟩
    exact ⟨a,(),b,trials_iff.mpr x,trials_iff.mpr y,eq⟩

def execute (f : File) : TrialCode (List Report) :=
  insist (!f.inputs.isEmpty) <| insist (!f.tests.isEmpty) (collect f.op f.tests f.inputs)

theorem execution_iff {f : File} {rs : List Report} :
    Flow.Runs machine (execute f) () rs () ↔ f.Execution rs := by
  constructor
  · intro h
    rw [execute] at h
    cases inputs : f.inputs.isEmpty <;> rw [inputs] at h
    · cases tests : f.tests.isEmpty <;> rw [tests] at h
      · exact ⟨inputs,tests,trials_iff.mp h⟩
      · rw [Flow.Linear.runs_iff] at h; cases h
    · rw [Flow.Linear.runs_iff] at h; cases h
  · intro h
    rw [execute,h.inputs,h.observations]
    exact trials_iff.mpr h.trials

def program (f : File) : TrialCode (List Report) :=
  (execute f).bind fun rs =>
    (AsyncLedger.test Report.clean rs).bind fun clean => insist clean (.done rs)

def Trace (f : File) (rs : List Report) :=
  Flow.VM.Trace expansion (Flow.VM.start (program f) ()) (Flow.VM.start (.done rs) ())

theorem trace_iff (f : File) (rs : List Report) : Trace f rs ↔ f.Success rs := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨ts,⟨⟩,run,h⟩
    rw [Flow.Linear.runs_iff,Flow.Linear.sequence,AsyncLedger.test_eq] at h
    cases clean : ts.all Report.clean with
    | false => rw [clean] at h; cases h
    | true =>
      rw [clean] at h
      change some (ts,()) = some (rs,()) at h
      cases h
      exact ⟨execution_iff.mp run,(every_iff ..).mp clean⟩
  · intro h
    refine ⟨rs,(),execution_iff.mpr h.execution,?_⟩
    rw [Flow.Linear.runs_iff,Flow.Linear.sequence,AsyncLedger.test_eq,(every_iff ..).mpr h.quiet]
    rfl

theorem Trace.getter {f : File} {rs : List Report} (run : Trace f rs)
    {xs : List Seed} (input : Input.getter xs ∈ f.inputs) :
    ∃ r ∈ rs, Queued f.op xs r ∧ writes .gets r.trace = 1 ∧
      writes .calls r.trace = xs.length ∧ r.world.unhandled = [] := by
  have post := ((trace_iff ..).mp run).post
  obtain ⟨r,mem,trial,_⟩ := post.covered _ input
  obtain ⟨_,clean,_⟩ := post.final _ mem
  cases trial with
  | getter queued =>
    exact ⟨r,mem,queued,queued.counts.1,queued.counts.2.1,clean⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ rs, Trace f rs := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ PromiseFlow.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f rs, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace f rs ∧ f.Post rs := by
  obtain ⟨ts,f,rs,lex,read,run⟩ := file
  exact ⟨ts,f,rs,lex,read,run,((trace_iff ..).mp run).post⟩

end JsProof.Test262.PromiseFlowComposition
