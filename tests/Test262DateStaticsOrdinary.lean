import Test262DateStatics
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateStatics.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateStatics.lexAll s | none
  let c ← DateStatics.parse ts
  return DateStatics.check c

theorem constructor_info : checked r#"assert(Date.hasOwnProperty("name"));
assert(Date.hasOwnProperty("UTC"));
assert.sameValue(Date.length, 7);
"# = some true := by kernel_rfl
theorem inherited_methods : checked r#"assert(!Date.hasOwnProperty("hasOwnProperty"));
assert(Function.prototype.isPrototypeOf(Date));
"# = some true := by kernel_rfl
theorem clock_value : checked r#"assert.sameValue(typeof Date.now(), "number");
assert(Date.hasOwnProperty("now"));
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateStatics.Ordinary.constructor_info
#print axioms JsProof.Test262.DateStatics.Ordinary.inherited_methods
#print axioms JsProof.Test262.DateStatics.Ordinary.clock_value

end JsProof.Test262.DateStatics.Ordinary
