import FlowLinearLaunchCheck
import FlowAsyncPromiseTryReaction
import FlowTraceFile
import Test262AsyncPromiseTry

/-!
Select a scheduler using the actual invocation. Receipt checks run on
the full history, covering observer arguments, promise slots and host
reports. The five-job bound is the original tape bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseTryComposition
open AsyncPromiseTry
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Flow.Linear (effect machine expansion fetch insist store)

def checks (f : File) (c : Context) (_ : World) (js : List Job) : List (World → Bool) :=
  [fun _ => matchResult f.client c.invocation.returned,
   fun t => decide (resultAt t c.invocation.cap.dest = some c.invocation.returned),
   fun t => decide (resultAt t c.observed = some Async.unitResult),
   fun t => decide (resultAt t c.notice.dest = some Async.unitResult),
   fun t => settledSlots t (List.range t.tasks.fresh),
   fun _ => decide (js.map (event c) = expected f c),
   fun t => decide (t.host.reports = [Async.undef]),
   fun t => decide (t.verdict = .complete)]

theorem checks_eq (f : File) (s : World) (last : Final) :
    (checks f last.context s last.jobs).all (· last.world) = f.complete last := by
  simp only [checks,File.complete,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

def Trace (f : File) (last : Final) :=
  ∃ first, LinearJobs.Launch.Checked (launch f) (processor f) (fun _ _ => 5) (checks f)
    initial last.context first last.jobs last.world

theorem trace_iff (f : File) (last : Final) :
    Trace f last ↔ f.Success last := by
  constructor
  · rintro ⟨s,run⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,launch_iff] at run
    exact ⟨⟨s,run.1⟩,run.2⟩
  · rintro ⟨⟨s,setup,drain,le⟩,ok⟩
    refine ⟨s,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,launch_iff]
    exact ⟨⟨setup,drain,le⟩,ok⟩

theorem Trace.before_queue {f : File} {last : Final} (run : Trace f last) :
    ∃ first, Started f last.context first ∧
      Reactions.Runs (engine f last.context) first last.jobs last.world ∧
      (∀ n, (engine f last.context).run first n = some last.world ↔ last.jobs.length ≤ n) := by
  obtain ⟨first,trace⟩ := run
  have actual := (LinearJobs.Launch.checked_iff.mp trace).1
  obtain ⟨go,drain,_⟩ := LinearJobs.Launch.trace_iff.mp actual
  exact ⟨first,launch_ok (launch_iff.mp go),drain,actual.budget⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass (helpers : Bool) := TraceFile.Pass lexAll (parse helpers) Trace

variable {helpers strict : Bool} {effective : String}

theorem pass_iff : Pass helpers strict effective ↔ AsyncPromiseTry.Pass helpers strict effective :=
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

end JsProof.Test262.AsyncPromiseTryComposition
