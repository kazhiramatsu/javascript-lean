import FlowClassRegExpLegacyRow

/-! Hoisting and every use of the var run in a single trace.
    Each cut retains both its current value and the complete heap. -/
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

theorem trace_iff {rs} : Trace name x rs z ↔ Ran name x rs z := by
  rw [result_iff]
  refine ⟨ran,?_⟩
  intro trace
  induction trace with
  | done => rfl
  | next head _ tail =>
    rw [run,step_iff.mp (row_iff.mpr head)]
    exact tail

def startProgram (p : Program) : Code Unit :=
  (boot p.name).bind fun _ => Flow.Series.compile (row p.name) p.rows

def File (p : Program) (y : Frame) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (startProgram p) zero) (Flow.VM.start (.done ()) y)

theorem file_iff {p} : File p y ↔ ∃ x, Started p.name x ∧ Ran p.name x p.rows y := by
  rw [File,Flow.VM.execution_iff,startProgram,Runs.bind_iff]
  exact ⟨fun ⟨_,_,b,rs⟩ => ⟨_,began.mp b,trace_iff.mp (Flow.VM.execution_iff.mpr rs)⟩,
    fun ⟨_,b,rs⟩ => ⟨(),_,began.mpr b,Flow.VM.execution_iff.mp (trace_iff.mpr rs)⟩⟩

def Complete (p : Program) := ∃ y, File p y

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨y,w⟩ => by obtain ⟨x,s,r⟩ := file_iff.mp w; exact ⟨x,y,s,r⟩,
    fun ⟨x,y,s,r⟩ => ⟨y,file_iff.mpr ⟨x,s,r⟩⟩⟩

theorem complete_check {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨z,done⟩
  obtain ⟨x,init,all⟩ := file_iff.mp done
  rw [check,boot_iff.mp (began.mpr init)]
  change (run p.name x p.rows).isSome = true
  rw [result_iff.mp (trace_iff.mpr all)]
  rfl

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
