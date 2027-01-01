import FlowAsyncPromiseMixedHandler
import FlowAsyncPromiseOrderFile
import Test262AsyncPromiseMixed

/-!
Keep native restoration, assimilation and adoption in the queue.
Filtering the full history recovers exactly the registered invocations,
while the cost bound applies to the full history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseMixedComposition
open AsyncPromiseMixed
open AsyncPromiseOrder (State Listener Entry Group Rows)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (dispatch progress progress_eq)

def route (f : File) (c : Context) (j : Job) : Code Unit :=
  if registered j then dispatch (handler f c) j else lift (PromiseMethodComposition.handle j)

theorem route_eq (f : File) (c : Context) (j : Job) (s : State) :
    store (route f c j) s = handle f c s j := by
  rw [route,handle]
  cases registered j with
  | true => exact process_eq ..
  | false =>
    rw [ite_eq_right (by decide),lift_store,
      PromiseNative.changed (PromiseMethodComposition.handle_exact s.world j)]
    rfl

def processor (f : File) (c : Context) : LinearJobs.Processor State Job where
  fifo := engine f c
  handle := route f c
  job j s t := by rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,route_eq]; exact Iff.rfl

def checks (f : File) (c : Context) (_ : State) (_ : List Job) : List (State → Bool) :=
  observed f c :: (progress ++
    [fun s => s.listeners.all (AsyncPromiseOrder.delivered s),
     fun s => (List.range s.world.tasks.fresh).all (fun i => (resultAt s i).isSome)])

theorem checks_eq (f : File) (first : State) (js : List Job) (last : Snapshot) :
    (checks f last.context first js).all (· last.state) = f.complete last := by
  simp only [checks,File.complete,List.all_append,progress_eq,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_assoc]

def Trace (f : File) (last : Snapshot) :=
  ∃ first js, LinearJobs.Launch.Checked (launch f) (processor f)
    budget (checks f) f.initial last.context first js last.state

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

theorem Trace.journal {f : File} {last : Snapshot} (ok : Trace f last) :
    ∃ s jobs, Flow.Runs machine (launch f) f.initial last.context s ∧
      Reactions.Runs (engine f last.context) s jobs last.state ∧
      jobs.filter registered = last.state.entries.map Entry.job ∧
      jobs.length ≤ budget last.context s ∧
      (∀ n, (engine f last.context).run s n = some last.state ↔ jobs.length ≤ n) := by
  obtain ⟨s,jobs,checked⟩ := ok
  have trace := (LinearJobs.Launch.checked_iff.mp checked).1
  obtain ⟨go,drain,bound⟩ := LinearJobs.Launch.trace_iff.mp trace
  have first := launch_ok (launch_iff.mp go)
  obtain ⟨_,_,log,entries,filtered⟩ := timeline (f := f) (c := last.context) drain
  have initial : s.entries = [] := first.effects.same
  rw [initial,List.nil_append] at entries
  exact ⟨s,jobs,Flow.Linear.runs_iff.mpr go,drain,by rw [entries,filtered],bound,trace.budget⟩

theorem Trace.reasons {f : File} {last : Snapshot} (ok : Trace f last)
    {unexpected expected : Values.Text} (probe : f.watch = .joined unexpected expected) :
    OnlyRejected (last.state.rows last.context.group) ∧
    Flow.Runs machine (text (last.state.rows last.context.group) 0 f.values.length)
      last.state.world expected last.state.world ∧
    last.state.world.tasks.lookup last.context.group.cap.dest =
      some (.settled (.rejected last.context.group.value)) := by
  obtain ⟨rejected,joined,result⟩ := ((trace_iff ..).mp ok).anyRejected probe
  exact ⟨rejected,text_iff.mpr joined,result⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass (helpers : Bool) := TraceFile.Pass lexAll (parse helpers) Trace

variable {helpers strict : Bool} {effective : String}

theorem pass_iff : Pass helpers strict effective ↔ AsyncPromiseMixed.Pass helpers strict effective :=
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

end JsProof.Test262.AsyncPromiseMixedComposition
