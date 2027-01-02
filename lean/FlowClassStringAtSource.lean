import FlowClassStringFunctionPort
import FlowClassStringLoopCall
import FlowLinearIsolate
import Test262StringAtPrimitive

/-! An ordinary function argument and a NativeFunction rendering both contain a left parenthesis. The representation may vary between calls. The text compiler itself takes this spelling as a parameter. -/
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

abbrev standIn : Text := [40]

theorem marked : Marked standIn := .head _

theorem models (s) :
    Flow.StringPlan.Models (StringFunctionText.FunctionFlow.engine s) (ops s) :=
  ⟨(StringFunctionText.FunctionFlow.models s).convert,(StringFunctionText.FunctionFlow.models s).probe⟩

theorem valid_input {op : Strings.Ops State} {s h v d u es}
    (normal : Strings.Executes op h (method.plan (string s) [v])
      ⟨.normal d,u,es⟩) : Strings.allowed s = true := by
  have got := Strings.run_iff.mpr normal
  have origin := (Strings.Position.normal_iff (.one .atIndex) (string s) [v]
    (ops := op) (h := h) (d := d) (final := u) (es := es)).mp got
  obtain ⟨_,str,t,_,_,_,read,_⟩ := origin
  change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
    (fun c => (c,h)) = some (.normal str,t) at read
  cases eq : Strings.allowed s with
  | false => rw [eq] at read; cases read
  | true => rfl

end JsProof.Test262.StringAtPrimitive.AtFlow
