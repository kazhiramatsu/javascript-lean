import Test262DateRelative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateRelative.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateRelative.lexAll s | none
  let c ← DateRelative.parse ts
  return DateRelative.check c

theorem short_year : checked r#"assertRelativeDateMs(new Date(69,11,31,23,59,58,997), -1003);
"# = some true := by kernel_rfl
theorem normalized_month : checked r#"assertRelativeDateMs(new Date(1972,1,29), 68169600000);
assertRelativeDateMs(new Date(1968,24), 0);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateRelative.Ordinary.short_year
#print axioms JsProof.Test262.DateRelative.Ordinary.normalized_month

end JsProof.Test262.DateRelative.Ordinary
