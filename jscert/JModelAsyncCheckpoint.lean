import JModelAsyncDriver

/-!
The same VM invocation records the script completion, store before
the checkpoint, the actual job history and the host observation.
The observer sees negative verdicts as well as normal completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Checkpoint
open Test262 Flow.Linear
open LinearJobs (Processor)

variable {S W J V A : Type} {m : Processor S J} {code : Code S A} {report : A → S → V}
  {s first t : S} {jobs : List J} {a : A} {v : V}

def program (m : Processor S J) (code : Code S A) (report : A → S → V) :
    LinearJobs.Code S J (A × S × List J × V) :=
  (LinearJobs.embed code).bind fun a => .read fun first =>
    (LinearJobs.scheduler m).drain.bind fun jobs => .read fun final =>
      .done (a,first,jobs,report a final)

def Trace (m : Processor S J) (code : Code S A) (report : A → S → V)
    (s : S) (a : A) (first : S) (jobs : List J) (v : V) (t : S) :=
  Flow.VM.Trace (LinearJobs.expansion m) (Flow.VM.start (program m code report) s)
    (Flow.VM.start (.done (a,first,jobs,v)) t)

theorem trace_iff : Trace m code report s a first jobs v t ↔
    effect code s = some (a,first) ∧ Reactions.Runs m.fifo first jobs t ∧ report a t = v := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,u,start,more⟩
    obtain ⟨history,last,run,finish⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.read_iff.mp more)
    rw [Flow.Runs.read_iff,Flow.Runs.done_iff] at finish
    obtain ⟨eq,rfl⟩ := finish
    cases eq
    exact ⟨LinearJobs.embed_iff.mp start,(LinearJobs.installed m).exact.mp run,rfl⟩
  · rintro ⟨start,run,rfl⟩
    exact ⟨_,_,LinearJobs.embed_iff.mpr start,.read (Flow.Runs.bind_iff.mpr
      ⟨_,_,(LinearJobs.installed m).exact.mpr run,.read .done⟩)⟩

theorem framed {w x u : W} :
    Trace (AsyncDriver.processor m) (Cell.right.embed code)
      (fun a p => report a p.2) (w,s) a (x,first) jobs v (u,t) ↔
    w = x ∧ x = u ∧ Trace m code report s a first jobs v t := by
  rw [trace_iff,trace_iff]
  have prefixEq : effect (Cell.right.embed code) (w,s) = some (a,x,first) ↔
      w = x ∧ effect code s = some (a,first) :=
    Flow.Linear.trace_iff.symm.trans
      (AsyncMachine.preserved.trans (and_congr Iff.rfl Flow.Linear.trace_iff))
  rw [prefixEq]
  constructor
  · rintro ⟨⟨rfl,begin⟩,steps,answer⟩
    obtain ⟨same,run⟩ := AsyncFifo.project steps
    exact ⟨rfl,same,begin,run,answer⟩
  · rintro ⟨rfl,rfl,start,steps,answer⟩
    exact ⟨⟨rfl,start⟩,AsyncFifo.lifted _ steps,answer⟩

theorem unique {b : A} {other last : S} {history : List J} {z : V}
    (one : Trace m code report s a first jobs v t)
    (two : Trace m code report s b other history z last) :
    a = b ∧ first = other ∧ jobs = history ∧ v = z ∧ t = last := by
  obtain ⟨left,run,rfl⟩ := trace_iff.mp one
  obtain ⟨right,steps,rfl⟩ := trace_iff.mp two
  cases Option.some.inj (left.symm.trans right)
  obtain ⟨rfl,rfl⟩ := run.deterministic steps
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.JSCert.Registered.Checkpoint
