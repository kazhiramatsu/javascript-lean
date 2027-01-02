import FlowClassStringAtSource

/-! Recover the executable argument and result from a relational witness. A normal observation implies a representable receiver in both the ordinary and callable branches. -/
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

theorem prepare_iff {x v h} : prepare x = some (v,h) ↔ Prepared x v h := by
  refine ⟨prepared,?_⟩
  intro made
  cases made with
  | plain => rfl
  | array _ made fresh =>
    rw [prepare,StringCalls.array,List.map_nil,Arrays.construct_iff.mpr made]
    exact congrArg some fresh

theorem eval_iff {s x tr} : run s x = some tr ↔ Evaluated s x tr := by
  refine ⟨evaluated,?_⟩
  rintro ⟨v,h,made,done⟩
  exact Assign.bind_some_iff.mpr ⟨(v,h),prepare_iff.mpr made,Strings.run_iff.mpr done⟩

theorem expr_valid {s x tr d} (seen : Evaluated s x tr) (value : tr.result = .normal d) :
    Strings.allowed s = true := by
  obtain ⟨v,h,_,made⟩ := seen
  rcases tr with ⟨r,t,events⟩
  cases value
  exact valid_input made

theorem input_ok {s q} (ok : Performed s q) : Strings.allowed s = true := by
  obtain ⟨_,result⟩ := ok
  rcases q with ⟨arg,d⟩
  cases result with
  | expr did hit => exact expr_valid did hit
  | callable _ all => exact valid_input (all standIn marked)

end JsProof.Test262.StringAtPrimitive.AtFlow
