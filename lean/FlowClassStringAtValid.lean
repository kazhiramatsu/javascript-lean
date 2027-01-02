import FlowClassStringAtParsed

/-! Unlike arbitrary program records, every successfully parsed program has a first row that verifies representability. -/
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

theorem parsed_check {ts p} (read : parse ts = some p) : check p = true ↔ Verified p := by
  rw [check_iff]
  refine ⟨And.left,fun ok => ⟨ok,?_⟩⟩
  cases seen : p.rows with
  | nil => exact False.elim (nonempty read seen)
  | cons q qs =>
    have member : q ∈ p.rows := by rw [seen]; exact .head _
    exact input_ok (ok.2.2 _ member)

theorem excluded {ts} : parse ts ≠ some emptyScript :=
  fun read => nonempty read rfl

end JsProof.Test262.StringAtPrimitive.AtFlow
