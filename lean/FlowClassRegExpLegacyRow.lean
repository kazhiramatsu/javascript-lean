import FlowClassRegExpLegacyCall

/-! Recover the executable step from the semantic trace,
    including the exact final heap rather than only its shape. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

theorem step_iff {r} :
    Runs machine (row name r) x () z ↔ step name x r = some z := by
  rw [row_iff]
  refine ⟨?_,stepped⟩
  rintro ⟨_,_,_,a,w,y,hit,wrote,seen,prior⟩
  have exec := Flow.Linear.runs_iff.mp (run_iff.mpr hit)
  rw [run_effect] at exec
  have store := save_iff.mp (saved.mpr wrote)
  have read := (Flow.Linear.Commands.exact_run (observe_effect ..)).mp
    ((observe_iff (array_preserved (projected hit) wrote)).mpr seen)
  apply Assign.bind_some_iff.mpr
  refine ⟨(.normal a,w),exec,?_⟩
  apply Assign.bind_some_iff.mpr
  refine ⟨y,store,?_⟩
  apply Assign.bind_some_iff.mpr
  refine ⟨z.heap,read,?_⟩
  cases z
  dsimp only at prior
  rw [← prior]
  rfl

def Trace (name : Option String) (x : Frame) (rs : List Row) (y : Frame) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (row name) rs) x)
    (Flow.VM.start (.done ()) y)

theorem append {rs tail} :
    Trace name x (rs ++ tail) y ↔ ∃ mid, Trace name x rs mid ∧ Trace name mid tail y :=
  Flow.Series.trace_append

theorem result_iff {rs} : Trace name x rs z ↔ run name x rs = some z := by
  rw [Trace,Flow.VM.execution_iff]
  induction rs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩
  | cons r rs ih =>
    rw [Flow.Series.cons,run,Option.bind_eq_bind,Assign.bind_some_iff]
    exact exists_congr fun _ => and_congr step_iff ih

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
