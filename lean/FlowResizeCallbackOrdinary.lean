import FlowResizeCallbackStore

/-! The Array version snapshots length at entry and follows the ordinary
probe policy. Check the result only after executing all callback effects.
The receiver's post-state and every recorded invocation belong to this
same execution. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeClosure
open IteratorResizeCallback
open IteratorResize (written extent)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open TypedArrayResize (format)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {e : Element} {le big derived : Bool} {before after : Block} {c : Case}
  {arg : Objects.ArrayCallback.Invocation} {z : Trail IteratorResizeCallback.State}
open TypedArrayFactoryComposition (required)

def arrayCall (c : Case) (big : Bool) (z : Trail IteratorResizeCallback.State) :=
  Flow.VM.Trace (Entry.machine (ordinary big)).expand
    (Flow.VM.start (Entry.invoke c (c.ops big) c.request 4) ⟨initial,[]⟩)
    (Flow.VM.start (.done z.result) ⟨z.heap,z.events.reverse⟩)

theorem call_iff : arrayCall c big z ↔
    Objects.ArrayCallback.Executes (c.ops big) initial c.request z ∧ z.events.length ≤ 4 := by
  rw [arrayCall,Flow.VM.execution_iff]
  change Runs (Entry.machine (ordinary big)) _ _ _ _ ↔ _
  rw [Entry.invoke_iff (ordinary_ok c big)]
  constructor
  · rintro ⟨other,run,bound,value,same⟩
    rw [List.append_nil] at same
    cases Typed.equal value same.symm
    exact ⟨run,bound⟩
  · exact fun ⟨run,bound⟩ => ⟨z,run,bound,rfl,by rw [List.append_nil]⟩

def arrayChecks (c : Case) (z : Trail IteratorResizeCallback.State) : Code Unit Unit :=
  require (z.heap.extra.resized = true) <|
    require (z.heap.extra.logRev.reverse = c.values) <|
      match z.result with
      | .normal v => require (c.result.test z.heap v = true) (.done ())
      | _ => .blocked "abrupt array callback"

def ArrayRun (c : Case) (big : Bool) (z : Trail IteratorResizeCallback.State) :=
  arrayCall c big z ∧ DataViewFlow.Trace (arrayChecks c z) () () ()

theorem array_iff : ArrayRun c big z ↔ Verified c big z := by
  rw [ArrayRun,call_iff,arrayChecks,required,required]
  constructor
  · rintro ⟨⟨run,bound⟩,resized,values,checked⟩
    refine ⟨run,bound,resized,values,?_⟩
    cases ret : z.result <;> rw [ret] at checked
    · exact ⟨_,rfl,expected_iff.mp (required.mp checked).1⟩
    · cases Flow.VM.execution_iff.mp checked
    · cases Flow.VM.execution_iff.mp checked
  · intro ok
    obtain ⟨v,ret,asserted⟩ := ok.result
    refine ⟨⟨ok.steps,ok.bound⟩,ok.resized,ok.values,?_⟩
    rw [ret]
    exact required.mpr ⟨expected_iff.mpr asserted,.refl⟩

end JsProof.Test262.ResizeClosure
