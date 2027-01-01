import FlowAsyncQueueDispatch
import FlowLinearTicks

/-!
Serial generator observers can overlap pending terminal jobs. The VM
recovers the complete ordered transcript and a tight cost of two jobs
per link plus one per await resumption. Failed or stalled clients only
get the unconditional credit bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncQueueComposition
open AsyncGeneratorQueue
open Flow.Linear (Code effect machine expansion fetch insist)
open Flow (Runs)

abbrev Trace (p : Client) := (implementation p).Trace

variable {p : Client} {s t : World} {jobs : List Job}

theorem trace_iff : Trace p s jobs t ↔ Evidence p s jobs t := by
  rw [Trace,(implementation p).trace_iff]
  constructor
  · intro exec
    have post := (account exec.start exec.steps).success exec.accepted.1
    exact ⟨exec.start,exec.steps,post,exec.steps.empty,exec.accepted.2,exec.queue,
      fun fuel => by rw [exec.replay fuel,post.jobs]⟩
  · exact fun ev => ⟨ev.launch,ev.steps,ev.observations.accept,ev.handled⟩

theorem cost {n : Nat} (run : Trace p s jobs t) :
    (∃ u, LinearJobs.Prefix (implementation p).processor s n u) ↔
      n ≤ 2 * p.links.length + t.data.log.waits := by
  have ev := trace_iff.mp run
  rw [← ev.observations.jobs]
  exact LinearJobs.splittable ev.steps

theorem accounting (run : (implementation p).Returned s jobs t) :
    Accounting p t.data jobs.length := by
  obtain ⟨launched,ran⟩ := (implementation p).returned_iff.mp run
  exact account launched ran

theorem pending (run : (implementation p).Returned s jobs t)
    (live : 0 < t.data.log.pending) : ¬ p.Passes := by
  rintro ⟨u,js,v,success⟩
  obtain ⟨left,right⟩ := (implementation p).returned_iff.mp run
  cases Option.some.inj (left.symm.trans success.start)
  obtain ⟨_,rfl⟩ := right.deterministic success.steps
  have none := ((account success.start success.steps).success success.accepted.1).allHandled
  exact Nat.ne_of_gt live none

abbrev Pass := AsyncEdgeComposition.File AsyncGeneratorQueue.lexAll AsyncGeneratorQueue.parse
  AsyncGeneratorQueue.Program.engine implementation

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncGeneratorQueue.Pass strict effective :=
  AsyncEdgeComposition.file_iff

theorem interpreted_iff :
    Pass strict effective ↔ AsyncGeneratorQueue.Interpreted strict effective :=
  AsyncEdgeComposition.semantics_iff rules AsyncGeneratorQueue.implements

theorem pass {header body source : String} {ts : AsyncGeneratorQueue.Tokens} {p : Client}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncGeneratorQueue.lexAll body = .ok ts)
    (parsed : AsyncGeneratorQueue.parse ts = some p) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict source) :=
  pass_iff.mpr (AsyncGeneratorQueue.pass bind comment tokens parsed ok strict)

theorem Pass.evidence (h : Pass strict effective) :
    ∃ ts p first js last, LexedWith AsyncGeneratorQueue.lexAll strict effective ts ∧
      AsyncGeneratorQueue.parse ts = some p ∧ Trace p first js last ∧
      Evidence p first js last ∧ PromiseSpec.Conforms (PromiseSpec.callbacks p.engine) js ∧
      PromiseSpec.Conforms (rules p) js := by
  obtain ⟨ts,p,tokens,read,first,js,last,run⟩ := h
  exact ⟨ts,p,first,js,last,tokens,read,run,trace_iff.mp run,run.both (AsyncGeneratorQueue.implements p)⟩

end JsProof.Test262.AsyncQueueComposition
