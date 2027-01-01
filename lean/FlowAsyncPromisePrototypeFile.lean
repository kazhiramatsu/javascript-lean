import FlowAsyncPromisePrototypeNotice
import FlowTraceFile
import Test262AsyncPromisePrototype

/-!
The first observer sees the result determined by the actual heap and
job sequence. All linked promises must settle before host acceptance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist isolate)


def checks (r : Ready) (_ : World) (_ : List Job) : List (World → Bool) :=
  [fun t => decide (t.verdict = .complete),
   fun t => t.host.reports == [Async.undef],
   fun t => decide (answer t r.watcher = some Async.unitResult),
   fun t => decide (answer t r.tail = some Async.unitResult),
   fun t => (List.range t.tasks.fresh).all (fun i => (answer t i).isSome)]

theorem checks_eq (s : Snapshot) (js : List Job) :
    (checks s.start s.notified js).all (· s.last) = s.complete := by
  simp only [checks,List.all_cons,List.all_nil,Bool.and_true,Snapshot.complete,Bool.and_assoc]

def Trace (f : File) (s : Snapshot) := ∃ js,
  LinearJobs.Launch.Checked (openFile f) (fun _ => PromiseNative.processor)
    (fun _ _ => f.links.length) checks {} s.start s.notified js s.last

theorem trace_iff (f : File) (s : Snapshot) : Trace f s ↔ f.Success s := by
  constructor
  · rintro ⟨js,run⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,open_iff] at run
    exact ⟨⟨run.1.1.1,run.1.1.2,js,run.1.2⟩,run.2⟩
  · rintro ⟨⟨begin,prior,js,h⟩,ok⟩
    refine ⟨js,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,open_iff]
    exact ⟨⟨⟨begin,prior⟩,h⟩,ok⟩

theorem Trace.history {f : File} {s : Snapshot} (run : Trace f s) :
    ∃ after, Reactions.Runs PromiseMethod.engine s.start.world
      (prior f.change s.start ++ ((notice f s.start,f.change.expected)::after)) s.last ∧
      after.length < f.links.length := ((trace_iff ..).mp run).1.history

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncPromisePrototype.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.valid = true ∧ Trace f last ∧ f.Post last := by
  obtain ⟨ts,f,last,lex,read,run⟩ := file
  exact ⟨ts,f,last,lex,read,(parse_iff.mp read).2,run,((trace_iff ..).mp run).post⟩

end JsProof.Test262.AsyncPromisePrototypeComposition
