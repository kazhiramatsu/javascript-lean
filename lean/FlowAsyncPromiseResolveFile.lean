import FlowAsyncPromiseResolveDispatch
import FlowTraceFile
import Test262AsyncPromiseResolve

/-!
Observe the live host, all permitted promise slots and the selected
branch after the queue drains. Each assignment has an internal trace
from argument evaluation to storage, including the losing-call case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseResolveComposition
open AsyncPromiseResolve
open PromiseMethod (World Job Pair Call)
open PromiseMethodComposition (Small)
open PromiseNative (returned changed)
open Flow.Linear (Code effect expansion store fetch insist)


def checks (c : Context) (_ : World) (_ : List Job) : List (World → Bool) :=
  [fun w => decide (w.verdict = .complete),
   fun w => decide (w.host.reports = [Async.undef]),
   fun w => (List.range w.tasks.fresh).all (permits w c),
   fun w => Snapshot.observation ⟨c,w⟩ |>.isSome]

theorem checks_eq (s : World) (js : List Job) (last : Snapshot) :
    (checks last.info s js).all (· last.world) = last.complete := by
  simp only [checks,Snapshot.complete,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

def Trace (p : File) (last : Snapshot) :=
  ∃ s js, LinearJobs.Launch.Checked (ready p) processor (fun _ _ => 64) checks {}
    last.info s js last.world

theorem trace_iff (p : File) (last : Snapshot) : Trace p last ↔ p.Success last := by
  constructor
  · rintro ⟨s,js,h⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,ready_iff] at h
    exact ⟨⟨s,js,⟨h.1.1,h.1.2.1⟩,h.1.2.2⟩,h.2⟩
  · rintro ⟨⟨s,js,run,le⟩,good⟩
    refine ⟨s,js,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,ready_iff]
    exact ⟨⟨run.start,run.steps,le⟩,good⟩

theorem Trace.assigned {p : File} {s : Snapshot} (run : Trace p s)
    {name timing expected watch} (form : p.entry = .assigned name timing expected watch) :
    ∃ first jobs r before req rest,
      Flow.VM.Trace expansion (Flow.VM.start (write s.info.cap req) before)
        (Flow.VM.start (.done r) r.written) ∧ Written s r ∧
      Execution p first jobs s ∧ (∀ n, p.runWith n = some s ↔ jobs.length ≤ n) ∧
      jobs = r.exited.tasks.queue ++ rest ∧ Async.Change r.exited.tasks s.world.tasks rest ∧
      ∀ later, effect (invoke s.info.cap later) s.world = some (Async.undef,s.world) := by
  obtain ⟨first,jobs,exec,budget,receipt⟩ := ((trace_iff ..).mp run).post.trace
  obtain ⟨r,ok,rest,head,change⟩ := receipt form
  obtain ⟨before,req,_,wrote⟩ := ok.assigned
  refine ⟨first,jobs,r,before,req,rest,write_iff.mpr wrote,ok,exec,budget,head,change,?_⟩
  intro later
  rw [invoke_eq]
  exact ok.laterIgnored later

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass (helpers : Bool) := TraceFile.Pass lexAll (parse helpers) Trace

variable {helpers strict : Bool} {effective : String}

theorem pass_iff : Pass helpers strict effective ↔ AsyncPromiseResolve.Pass helpers strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse helpers ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass helpers strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass helpers strict effective) :
    ∃ ts f s, LexedWith lexAll strict effective ts ∧ parse helpers ts = some f ∧
      f.helper = helpers ∧ Trace f s ∧ f.Post s := by
  obtain ⟨ts,f,s,lex,read,run⟩ := file
  exact ⟨ts,f,s,lex,read,(parse_iff.mp read).2,run,((trace_iff ..).mp run).post⟩

end JsProof.Test262.AsyncPromiseResolveComposition
