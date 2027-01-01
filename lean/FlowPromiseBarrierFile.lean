import FlowPromiseBarrierIteration
import FlowPromiseExecutorBody
import FlowTraceFile
import Test262PromiseBarrier

/-!
Use the constructor body from the capability model before reading the
resolver. The entire iterator and saved-callback suffix share a single
store. A passing execution also establishes publication accounting.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBarrierComposition
open PromiseBarrier
open Flow.Linear (effect machine expansion fetch insist store store_then store_bind store_iff)

def construct : Code Unit :=
  (log .enter).bind fun _ =>
    (PromiseExecutorComposition.construct customBody).bind fun capability =>
      insist capability.error.isNone <|
        (log .provide).bind fun _ => (log .read).bind fun _ => log .iterator

theorem construct_eq (s : World) : store construct s = some s.construct := by
  rw [construct,store_then]
  change store ((PromiseExecutorComposition.construct customBody).bind fun capability =>
    insist capability.error.isNone <|
      (log .provide).bind fun _ => (log .read).bind fun _ => log .iterator) (s.log .enter) = _
  rw [store_bind,PromiseExecutorComposition.construct_eq]
  rfl

def execute (f : File) : Code Unit :=
  (verify f.method none f.before).bind fun _ => construct.bind fun _ =>
    (loop f f.items).bind fun _ => block f f.after

theorem execute_iff {f : File} {t : World} :
    Flow.Runs machine (execute f) {} () t ↔ Evaluated f t := by
  rw [execute,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,a,pre,rest⟩
    rw [store_iff,verify_eq,verify_iff] at pre
    obtain ⟨⟨⟩,u,init,more⟩ := Flow.Runs.bind_iff.mp rest
    rw [store_iff,construct_eq] at init
    cases Option.some.inj init
    obtain ⟨⟨⟩,b,items,done⟩ := Flow.Runs.bind_iff.mp more
    exact ⟨a,b,pre,loop_iff.mp items,block_iff.mp done⟩
  · intro ev
    obtain ⟨a,b,pre,items,done⟩ := ev.stages
    refine ⟨(),a,?_,Flow.Runs.bind_iff.mpr ⟨(),a.construct,?_,
      Flow.Runs.bind_iff.mpr ⟨(),b,loop_iff.mpr items,block_iff.mpr done⟩⟩⟩
    · rw [store_iff,verify_eq,verify_iff]
      exact pre
    · rw [store_iff,construct_eq]

def program (h : Helpers) (f : File) : Code Unit :=
  Flow.Linear.observe [fun _ => decide (h = f.helper)] <|
    (execute f).bind fun _ => Flow.Linear.observe [fun t => decide (t.assertions ≠ 0)] (.done ())

def Trace (h : Helpers) (f : File) (t : World) :=
  Flow.VM.Trace expansion (Flow.VM.start (program h f) {}) (Flow.VM.start (.done ()) t)

theorem trace_iff (h : Helpers) (f : File) (t : World) :
    Trace h f t ↔ f.Execution h t := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Linear.observe_iff,List.all_cons,List.all_nil,
    Bool.and_true,decide_eq_true_eq,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨required,⟨⟩,u,exec,obs⟩
    rw [Flow.Linear.observe_iff,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq,
      Flow.Runs.done_iff] at obs
    cases obs.2.2
    exact ⟨required,execute_iff.mp exec,obs.1⟩
  · intro ok
    refine ⟨ok.required,(),t,execute_iff.mpr ok.evaluation,?_⟩
    rw [Flow.Linear.observe_iff,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq]
    exact ⟨ok.observed,.done⟩

theorem check_iff (h : Helpers) (f : File) :
    f.check h = true ↔ ∃ t, Trace h f t := by
  rw [File.check_iff]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(trace_iff ..).mpr h⟩,fun ⟨t,h⟩ => ⟨t,(trace_iff ..).mp h⟩⟩

def Pass (h : Helpers) := TraceFile.Pass lexAll parse (Trace h)

variable {strict : Bool} {effective : String} {helper : Helpers}

theorem pass_iff : Pass helper strict effective ↔ PromiseBarrier.Pass helper strict effective :=
  TraceFile.transport (trace_iff helper)

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check helper = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff helper f) ok strict

theorem Pass.completed (file : Pass helper strict effective) :
    ∃ ts f out, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace helper f out ∧ f.Post helper out :=
  TraceFile.Pass.post file fun _ _ h => ((trace_iff ..).mp h).post

end JsProof.Test262.PromiseBarrierComposition
