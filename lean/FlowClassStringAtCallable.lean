import FlowClassStringAtType

/-! A callable index is allocated after lookup. For any rendering containing the parameter-list opener, the numeric event is NaN and the selected unit is at index zero. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

def callable (source s : Text) : Code (Strings.Trace State) :=
  StringOverride.OverrideFlow.allocate.bind fun ids =>
  Flow.StringPlan.compile (StringFunctionText.FunctionFlow.engine source) (ops source)
    (method.plan (string s) [.object ids.1])

theorem callable_ran {source s} (valid : Strings.allowed s = true) (mark : Marked source) :
    Runs machine (callable source s) start ⟨.normal (headUnit s),heap,events s⟩ heap :=
  .bind StringFunctionText.FunctionFlow.declares
    ((Flow.StringPlan.run_iff (models source)).mpr ⟨callable_at valid mark,rfl⟩)

theorem callable_iff {source s tr t} (valid : Strings.allowed s = true) (mark : Marked source) :
    Runs machine (callable source s) start tr t ↔
      tr = ⟨.normal (headUnit s),heap,events s⟩ ∧ t = heap := by
  constructor
  · intro ran; exact fixed ran (callable_ran valid mark)
  rintro ⟨rfl,rfl⟩
  exact callable_ran valid mark

end JsProof.Test262.StringAtPrimitive.AtFlow
