import FlowAsyncPromiseDispatchQueue
import FlowLinearObserve
import Test262AsyncPromiseDispatchResult

/-!
The verified path includes the complete invocation and drain. The
unverified execution equation also covers rejected calls and a pending
empty race. The terminal tests reject both of those paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseDispatchComposition
open AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work Batch)
open AsyncLedger (Step)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

def setup (f : File) : Step Call :=
  (opening f).bind fun x => (connect x f.route).bind fun _ => .done x

def beginLoop (f : File) : Body Call :=
  (Flow.Linear.isolate {} (setup f)).bind fun p => .write (initial p.2) (.done p.1)

theorem begin_eq (f : File) (b : Loop) :
    effect (beginLoop f) b =
      (f.begin >>= fun x => (x.start f.route).map (Prod.mk x)) := by
  rw [beginLoop,Flow.Linear.sequence,Flow.Linear.isolate_eq,setup,
    Flow.Linear.sequence,opening_eq]
  cases f.begin with
  | none => rfl
  | some x =>
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind,outcome]
    rw [Flow.Linear.resume,← connect_eq_start]
    cases store (connect x f.route) x.cursor.ledger <;> rfl

def run (f : File) : Body Call :=
  (beginLoop f).bind fun x =>
    (queue f x.cursor.counts (x.plan f.route)).bind fun _ => .done x

theorem run_eq (f : File) (b : Loop) :
    effect (run f) b = f.run.map (fun out => (out.call,out.last)) := by
  rw [run,Flow.Linear.sequence,begin_eq,File.run]
  cases f.begin with
  | none => rfl
  | some x =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases x.start f.route with
    | none => rfl
    | some first =>
      dsimp only [Option.map,Option.bind]
      rw [Flow.Linear.resume,queue_eq]
      cases drain f x.cursor.counts first (x.plan f.route) <;> rfl

theorem execution {f : File} {out : ResultView} :
    Flow.Runs machine (run f) (initial {}) out.call out.last ↔ f.Execution out := by
  rw [Flow.Linear.runs_iff,run_eq,← File.run_iff]
  obtain ⟨x,t⟩ := out
  cases f.run with
  | none => constructor <;> intro h <;> cases h
  | some p => cases p <;> constructor <;> intro h <;> cases h <;> rfl

def checks (f : File) (x : Call) : List (Loop → Bool) :=
  [fun _ => !x.aborted,
   fun _ => !x.pending,
   fun _ => f.observed x,
   fun b => b.seen == f.setup.outcomes,
   fun b => b.batch.inspected == expected f.operation f.setup.outcomes] ++
   AsyncLedger.checks Loop.batch

theorem checks_eq (f : File) (out : ResultView) :
    (checks f out.call).all (· out.last) = f.agrees out := by
  rw [checks,List.all_append,AsyncLedger.checks_eq,File.agrees]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

def program (f : File) : Body Call :=
  (run f).bind fun x => Flow.Linear.observe (checks f x) (.done x)

def Trace (f : File) (out : ResultView) :=
  Flow.VM.Trace expansion (Flow.VM.start (program f) (initial {}))
    (Flow.VM.start (.done out.call) out.last)

theorem trace_iff (f : File) (out : ResultView) : Trace f out ↔ f.Success out := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,t,a,b⟩
    rw [Flow.Linear.observe_iff,Flow.Runs.done_iff] at b
    obtain ⟨ok,eq,endState⟩ := b
    subst x t
    rw [checks_eq,File.agrees_iff] at ok
    exact ⟨execution.mp a,ok⟩
  · rintro ⟨ran,valid⟩
    refine ⟨out.call,out.last,execution.mpr ran,Flow.Linear.observe_iff.mpr ⟨?_,.done⟩⟩
    rwa [checks_eq,File.agrees_iff]

end JsProof.Test262.AsyncPromiseDispatchComposition
