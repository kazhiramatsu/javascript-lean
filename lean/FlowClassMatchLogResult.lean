import FlowClassMatchLogInspect

/-! Require post-call observations without modifying the result or the resulting heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}
open RegExpMatch (initial borrowedBase loan)
open RegExpMatchError.ErrorFlow (inherit inherited)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags.FlagFlow (definePlan define_effect)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
variable {p : Program} {q : RegExpMatchAll.Result}

def program (p : Program) : Plan (Context × RegExpMatchAll.Result) :=
  (run p.source).bind fun pair =>
  (heapCell.embed (assertions pair.1.log p.expected)).bind fun _ => .done pair

def Trace (p : Program) (c : Context) (q : RegExpMatchAll.Result) (t : World) :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done (c,q)) r) ∧ r.heap = t

theorem trace_iff :
    Trace p c q t ↔ Invoked p.source c q t ∧ Observed c.log t p.expected := by
  constructor
  · rintro ⟨r,trace,rfl⟩
    obtain ⟨⟨_,_⟩,w,ran,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨_,_,read,last⟩ := Runs.bind_iff.mp rest
    cases last
    obtain ⟨_,check,rfl⟩ := heapCell.frame.mp read
    obtain ⟨yes,rfl⟩ := (test ..).run.mp check
    exact ⟨run_iff.mp ⟨w,ran,rfl⟩,observation.mp yes⟩
  rintro ⟨called,seen⟩
  obtain ⟨r,ran,rfl⟩ := run_iff.mpr called
  exact ⟨r,Flow.VM.execution_iff.mpr (.bind ran
    (.bind (heapCell.frame.mpr ⟨r.heap,(test ..).run.mpr ⟨observation.mpr seen,rfl⟩,rfl⟩)
      .done)),rfl⟩

theorem invoked_iff : Invoked x c q t ↔ execute x = some (c,q,t) := by
  refine ⟨?_,invoked⟩
  rintro ⟨h,ready,seen,called⟩
  rw [execute,ready]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (resolves.mpr seen),RegExpMatchAll.run_iff.mpr called]
  rfl

end JsProof.Test262.RegExpMatchOrder.OrderFlow
