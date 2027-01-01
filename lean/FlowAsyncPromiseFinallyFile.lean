import FlowAsyncPromiseFinallyPause
import FlowTraceFile
import Test262AsyncPromiseFinally

/-!
A full trace drains the same FIFO used for finite cuts. Every pause
within its budget has a unique continuation. Check the selected return,
receiver history, allocation order, settlements and host together.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


def requirements (f : File) (_ : Unit) (_ : State) (_ : List Job) : List (State → Bool) :=
  [fun s => decide (resultAt s f.destination = some f.expected),
   fun s => decide (s.observed = f.observations),
   fun s => decide (s.publicCalls.map Call.source = f.receivers),
   fun s => decide (s.allocations.map Birth.id = List.range s.world.tasks.fresh),
   fun s => settledAll s s.world.tasks.fresh,
   fun s => decide (s.world.host.reports = [Async.undef]),
   fun s => decide (s.world.verdict = .complete)]

theorem requirements_eq (f : File) (s : State) (js : List Job) (t : State) :
    (requirements f () s js).all (· t) = f.complete t := by
  simp only [requirements,List.all_cons,List.all_nil,Bool.and_true,File.complete,Bool.and_assoc]

def Full (f : File) (s : State) (js : List Job) (t : State) :=
  LinearJobs.Launch.Checked (launch f) (processor f) (fun _ _ => 8)
    (requirements f) (initial f) () s js t

def Trace (f : File) (t : State) := ∃ s js, Full f s js t

theorem full_iff (f : File) (s : State) (js : List Job) (t : State) :
    Full f s js t ↔ (f.launch = some s ∧ Reactions.Runs f.engine s js t ∧ js.length ≤ 8) ∧
      f.complete t = true := by
  rw [Full,LinearJobs.Launch.checked_iff,requirements_eq,LinearJobs.Launch.trace_iff,
    ← Flow.Linear.runs_iff,Flow.Linear.store_iff,launch_eq]
  exact Iff.rfl

theorem trace_iff (f : File) (t : State) : Trace f t ↔ f.Success t := by
  constructor
  · rintro ⟨s,js,run⟩
    obtain ⟨h,ok⟩ := (full_iff ..).mp run
    exact ⟨⟨s,js,h⟩,ok⟩
  · rintro ⟨⟨s,js,run⟩,ok⟩
    exact ⟨s,js,(full_iff ..).mpr ⟨run,ok⟩⟩

theorem Full.pause_at {f : File} {n : Nat} {s t : State} {js : List Job} (run : Full f s js t) :
    ((∃ u, Pause f n u) ↔ n ≤ js.length) ∧
      ∀ u, Pause f n u → Reactions.Runs f.engine u (js.drop n) t := by
  constructor
  · constructor
    · rintro ⟨u,x,h⟩
      exact (h.suffix run).2.2.1
    · intro le
      obtain ⟨u,h⟩ := (LinearJobs.Launch.Checked.has_cut run).mpr le
      exact ⟨u,s,h⟩
  · rintro u ⟨x,h⟩
    exact (h.suffix run).2.2.2

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass (helpers : Bool) := TraceFile.Pass lexAll (parse helpers) Trace

variable {helpers strict : Bool} {effective : String}

theorem pass_iff : Pass helpers strict effective ↔ AsyncPromiseFinally.Pass helpers strict effective :=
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

end JsProof.Test262.AsyncPromiseFinallyComposition
