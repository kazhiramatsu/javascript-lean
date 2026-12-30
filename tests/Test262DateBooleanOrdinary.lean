import Test262DateBoolean
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateBoolean.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateBoolean.lexAll s | none
  let c ← DateBoolean.parse ts
  return DateBoolean.check c

theorem negative_zero : checked r#"Date.prototype.toString=function(){return -0;};
Date.prototype.valueOf=function(){return 1;};
assert.sameValue(new Date == false,true);
assert.sameValue(true == new Date,false);
"# = some true := by kernel_rfl
theorem string_priority : checked r#"Date.prototype.toString=function(){return 1;};
Date.prototype.valueOf=function(){return 9;};
assert.sameValue(false == new Date,false);
assert.sameValue(new Date == true,true);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateBoolean.Ordinary.negative_zero
#print axioms JsProof.Test262.DateBoolean.Ordinary.string_priority

end JsProof.Test262.DateBoolean.Ordinary
