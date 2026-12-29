import Test262DateRelative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateRelative.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateRelative.lexAll s | none
  let c ← DateRelative.parse ts
  return DateRelative.check c

theorem wrong_month : checked r#"assertRelativeDateMs(new Date(1974,1), 0);
"# = some false := by kernel_rfl
theorem sign_changed : checked r#"assertRelativeDateMs(new Date(69,11,31,23,59,58,997), 1003);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateRelative.Wrong.wrong_month
#print axioms JsProof.Test262.DateRelative.Wrong.sign_changed

end JsProof.Test262.DateRelative.Wrong
