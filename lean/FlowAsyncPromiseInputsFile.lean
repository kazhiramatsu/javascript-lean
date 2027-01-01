import FlowAsyncPromiseInputsObserver
import FlowTraceFile
import Test262AsyncPromiseInputs

/-!
The pending case checks all three native promise slots and rules out a
spurious observer delivery. Both branches require a completed host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

def conditions (c : Context) : Client → List (State → Bool)
  | .pending =>
    [fun s => noInput s c.origin,
     fun s => waiting s c.origin.cap.dest c.watcher,
     fun s => waiting s c.watcher.dest c.child,
     fun s => leaf s c.child.dest,
     fun s => (List.range s.world.tasks.fresh).all (fun i => related c i || (resultAt s i).isSome),
     fun s => s.entries.all (fun e => !related c e.listener.cap.dest)]
  | .inspect b xs _ _ =>
    [fun s => observed c s b xs]

theorem conditions_eq (c : Context) (x : Client) (s : State) :
    (conditions c x).all (· s) = accepted c s x := by
  cases x <;> simp only [conditions,accepted,pending,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_assoc]

def checks (f : File) (c : Context) (_ : State) (_ : List Job) : List (State → Bool) :=
  conditions c f.client ++
    [fun s => s.world.host.reports == [Async.undef],
     fun s => f.client.direct || s.entries.any Entry.notice,
     fun s => decide (s.world.verdict = .complete)]

theorem checks_eq (f : File) (first : State) (js : List Job) (last : Snapshot) :
    (checks f last.context first js).all (· last.state) = f.complete last := by
  simp only [checks,File.complete,List.all_append,conditions_eq,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_assoc]

def Trace (f : File) (last : Snapshot) :=
  ∃ first js, LinearJobs.Launch.Checked (launch f) (processor f)
    (fun _ s => s.listeners.length) (checks f) (root f) last.context first js last.state

theorem trace_iff (f : File) (last : Snapshot) :
    Trace f last ↔ f.Success last := by
  constructor
  · rintro ⟨s,js,run⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,launch_iff] at run
    exact ⟨⟨s,js,run.1⟩,run.2⟩
  · rintro ⟨⟨s,js,setup,drain,le⟩,ok⟩
    refine ⟨s,js,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,launch_iff]
    exact ⟨⟨setup,drain,le⟩,ok⟩

theorem Trace.sequence {f : File} {last : Snapshot} (run : Trace f last) :
    ∃ o t u s js, Flow.Runs machine (prepare f) (root f) o t ∧
      Flow.Runs machine (install o f.client) t last.context u ∧
      Flow.Runs machine (statements f.later) u () s ∧
      Reactions.Runs (engine f last.context) s js last.state ∧
      (∀ n, (engine f last.context).run s n = some last.state ↔ js.length ≤ n) := by
  obtain ⟨s,js,h⟩ := run
  have actual := (LinearJobs.Launch.checked_iff.mp h).1
  obtain ⟨go,drain,_⟩ := LinearJobs.Launch.trace_iff.mp actual
  obtain ⟨o,t,u,a,b,d⟩ := registration.mp (Flow.Linear.runs_iff.mpr go)
  exact ⟨o,t,u,s,js,a,b,d,drain,actual.budget⟩

theorem Trace.empty_race {f : File} {last : Snapshot} (run : Trace f last)
    (pulseOnly : f.client = .pending) :
    Dormant last.context last.state ∧ last.state.world.tasks.queue = [] ∧
    ∃ e ∈ last.state.entries, e.chosen = some .done ∧ e.arg = Async.unitResult := by
  have post := ((trace_iff ..).mp run).post
  have result := post.result
  have notified := post.notified
  rw [pulseOnly] at result notified
  exact ⟨result,post.drained,notified.resolve_left (fun h => by cases h)⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass (helpers : Bool) := TraceFile.Pass lexAll (parse helpers) Trace

variable {helpers strict : Bool} {effective : String}

theorem pass_iff : Pass helpers strict effective ↔ AsyncPromiseInputs.Pass helpers strict effective :=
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

end JsProof.Test262.AsyncPromiseInputsComposition
