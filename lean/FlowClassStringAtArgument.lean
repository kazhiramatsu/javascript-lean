import FlowClassStringAtCallable

/-! Ordinary indices are either closed values or a freshly created empty array. The array conversion follows the array join program before the index calculation. -/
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

open StringCalls.ArgumentFlow (input input_effect)

def expression : StringAtPrimitive.Value → Code V
  | .plain d => .done (.primitive d)
  | .empty => input (.list [])

theorem expression_effect (x) : effect (expression x) start = prepare x := by
  cases x with
  | plain => rfl
  | empty => exact input_effect (.list []) start

def plain (s : Text) (x : StringAtPrimitive.Value) : Code (Strings.Trace State) :=
  (expression x).bind fun v =>
    Flow.StringPlan.compile StringCalls.CallFlow.engine StringCalls.ops (method.plan (string s) [v])

theorem plain_iff {s x tr t} :
    Runs machine (plain s x) start tr t ↔ run s x = some tr ∧ tr.heap = t := by
  rw [plain,Flow.Linear.joined,eval_iff]
  constructor
  · rintro ⟨v,h,prep,call⟩
    obtain ⟨ran,eq⟩ := (Flow.StringPlan.run_iff StringCalls.CallFlow.models).mp call
    exact ⟨⟨v,h,prepared ((expression_effect x).symm.trans prep),ran⟩,eq⟩
  rintro ⟨⟨v,h,prep,ran⟩,eq⟩
  exact ⟨v,h,(expression_effect x).trans (prepare_iff.mpr prep),
    (Flow.StringPlan.run_iff StringCalls.CallFlow.models).mpr ⟨ran,eq⟩⟩

end JsProof.Test262.StringAtPrimitive.AtFlow
