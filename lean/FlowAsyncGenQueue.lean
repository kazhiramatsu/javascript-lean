import FlowAsyncGenJob
import Test262AsyncGenObserve

/-! The loop engine supplies the actual FIFO and removes its head
    before each expanded continuation. Job history is an output of
    execution. It cannot be chosen to skip inconvenient reactions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

open AsyncPost (loopJobs)
variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def scheduler (p : AsyncGen.Program) :
    QueueComposition.Scheduler World Job Unit (List Job) :=
  ⟨(),id,some,fun _ => rfl,job p⟩

def expansion (p : AsyncGen.Program) : Flow.Expansion World Unit (List Job) :=
  fun _ => (scheduler p).dispatch (loopJobs p)

def machine (p : AsyncGen.Program) := Flow.plain (expansion p)

theorem installed (p : AsyncGen.Program) :
    (scheduler p).Fits (loopJobs p) (machine p) :=
  ⟨fun _ => trivial,rfl,fun j _ _ => job_exact p j⟩

def Drains (p : AsyncGen.Program) (s : World) (history : List Job) (t : World) : Prop :=
  Flow.VM.Trace (expansion p) (Flow.VM.start (scheduler p).drain s)
    (Flow.VM.start (.done history) t)

theorem generic_iff :
    Drains p s jobs t ↔ QueueComposition.Executes (loopJobs p) s jobs t :=
  (installed p).equivalent

theorem drains_iff :
    Drains p s jobs t ↔ Reactions.Runs (loopJobs p) s jobs t :=
  generic_iff.trans QueueComposition.executes_iff

theorem quiesces_iff : (∃ history, Drains p s history t) ↔ Quiesces p s t :=
  (exists_congr fun _ => drains_iff).trans AsyncPost.loop_iff.symm

theorem Drains.fifo (run : Drains p s jobs t) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added :=
  job_promises (drains_iff.mp run)

theorem Drains.inspect_count {id n : Nat} {v : Async.Value}
    (run : Drains p s ((.inspect id,.fulfilled v) :: jobs) t)
    (observer : p.observer = .count n) (ok : AsyncGen.Accepted t) : s.count = n :=
  AsyncGen.inspect_count observer (drains_iff.mp run) ok

theorem Drains.inspect_rejection {id n : Nat} {reason : Async.Value}
    {expected : Fault} {msg : Values.Text}
    (run : Drains p s ((.inspect id,.rejected reason) :: jobs) t)
    (observer : p.observer = .rejectsAfter n expected msg) (ok : AsyncGen.Accepted t) :
    s.count = n ∧ s.fault reason = some expected :=
  AsyncGen.inspect_rejection observer (drains_iff.mp run) ok

end JsProof.Test262.AsyncGenComposition
