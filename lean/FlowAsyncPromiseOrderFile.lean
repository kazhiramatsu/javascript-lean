import FlowAsyncPromiseOrderDispatch
import FlowTraceFile
import Test262AsyncPromiseOrder

/-!
Run each declaration, expression and callback before checking progress
and host reports. Waiting observers are admissible only at slots for
which the selected combinator permits a pending result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseOrderComposition
open AsyncPromiseOrder
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist)

def progress : List (State → Bool) :=
  [fun s => !s.groups.isEmpty,
   fun s => s.groups.all (agrees s),
   fun s => s.listeners.all (completed s),
   fun s => (List.range s.world.tasks.fresh).all (allowed s),
   fun s => s.world.tasks.queue.isEmpty,
   fun s => s.world.tasks.unhandled.isEmpty,
   fun s => s.world.host.checks,
   fun s => s.world.host.reports == [Async.undef],
   fun s => s.entries.any Entry.notice]

theorem progress_eq (s : State) :
    progress.all (· s) = (s.progress && s.hostOK) := by
  simp only [progress,State.progress,State.hostOK,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_assoc]

def checks (f : File) (_ : Unit) (_ : State) (_ : List Job) : List (State → Bool) :=
  progress ++
    [fun s => !s.world.sequence.isEmpty,
     fun s => PromiseMethod.successive 0 s.world.sequence,
     fun s => s.entries.any (Entry.probes checkedSequence),
     fun s => s.entries.any (Entry.probes checkedArray) == f.compare]

theorem checks_eq (f : File) (s : State) (js : List Job) (last : State) :
    (checks f () s js).all (· last) = f.complete last := by
  simp only [checks,File.complete,List.all_append,progress_eq,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_assoc]

def Trace (f : File) (last : State) :=
  ∃ first js, LinearJobs.Launch.Checked (scriptPlan f.statements) (fun _ => processor)
    (fun _ s => s.listeners.length) (checks f) {} () first js last

theorem trace_iff (f : File) (last : State) : Trace f last ↔ f.Success last := by
  constructor
  · rintro ⟨s,js,run⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,
      ← Flow.Linear.runs_iff,Flow.Linear.store_iff,script_eq] at run
    exact ⟨⟨s,js,run.1⟩,run.2⟩
  · rintro ⟨⟨s,js,setup,drain,le⟩,ok⟩
    refine ⟨s,js,?_⟩
    rw [LinearJobs.Launch.checked_iff,checks_eq,LinearJobs.Launch.trace_iff,
      ← Flow.Linear.runs_iff,Flow.Linear.store_iff,script_eq]
    exact ⟨⟨setup,drain,le⟩,ok⟩

theorem Trace.before_queue {f : File} {last : State} (run : Trace f last) :
    ∃ s js, Setup {} s ∧ Reactions.Runs engine s js last ∧
      (∀ n, engine.run s n = some last ↔ js.length ≤ n) := by
  obtain ⟨s,js,h⟩ := run
  have actual := (LinearJobs.Launch.checked_iff.mp h).1
  obtain ⟨go,drain,_⟩ := LinearJobs.Launch.trace_iff.mp actual
  exact ⟨s,js,setup (Flow.Linear.trace_iff.mpr go),drain,actual.budget⟩

theorem Trace.boundaries {f : File} {last : State} {e : Entry} (run : Trace f last)
    (event : e ∈ last.entries) :
    PromiseMethod.successive 0 e.before = true ∧
    PromiseMethod.successive 0 e.after = true ∧
    ∀ xs ys, e.after = xs ++ ys → PromiseMethod.successive 0 xs = true :=
  ((trace_iff ..).mp run).boundaries event

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass (compare : Bool) := TraceFile.Pass lexAll (parse compare) Trace

variable {compare strict : Bool} {effective : String}

theorem pass_iff : Pass compare strict effective ↔ AsyncPromiseOrder.Pass compare strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse compare ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass compare strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass compare strict effective) :
    ∃ ts f s, LexedWith lexAll strict effective ts ∧ parse compare ts = some f ∧
      f.compare = compare ∧ Trace f s ∧ f.Post s := by
  obtain ⟨ts,f,s,lex,read,run⟩ := file
  exact ⟨ts,f,s,lex,read,(parsed read).2.2,run,((trace_iff ..).mp run).post⟩

end JsProof.Test262.AsyncPromiseOrderComposition
