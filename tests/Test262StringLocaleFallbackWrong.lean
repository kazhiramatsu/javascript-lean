import Test262StringLocaleFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleFallback.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleFallback.lexAll s | none
  let c ← StringLocaleFallback.parse ts
  return StringLocaleFallback.check c

theorem wrong_length : checked r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 0) { throw new Test262Error('size'); }"# = some false := by kernel_rfl
theorem wrong_first : checked r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "2") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }"# = some false := by kernel_rfl
theorem wrong_reason : checked r#"var sender = { toString: function(){ return {}; }, valueOf: function() { throw "stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var result = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (reason) {
  if (reason !== "miss") { throw new Test262Error("wrong"); }
}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleFallback.Wrong.wrong_length
#print axioms JsProof.Test262.StringLocaleFallback.Wrong.wrong_first
#print axioms JsProof.Test262.StringLocaleFallback.Wrong.wrong_reason

end JsProof.Test262.StringLocaleFallback.Wrong
