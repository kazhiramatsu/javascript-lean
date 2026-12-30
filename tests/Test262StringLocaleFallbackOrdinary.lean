import Test262StringLocaleFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleFallback.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleFallback.lexAll s | none
  let c ← StringLocaleFallback.parse ts
  return StringLocaleFallback.check c

theorem size : checked r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }"# = some true := by kernel_rfl
theorem text : checked r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 'AB'; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "ab") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 2) { throw new Test262Error('size'); }"# = some true := by kernel_rfl
theorem abrupt : checked r#"var sender = { toString: function(){ return {}; }, valueOf: function() { throw "stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var result = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (reason) {
  if (reason !== "stop") { throw new Test262Error("wrong"); }
}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleFallback.Ordinary.size
#print axioms JsProof.Test262.StringLocaleFallback.Ordinary.text
#print axioms JsProof.Test262.StringLocaleFallback.Ordinary.abrupt

end JsProof.Test262.StringLocaleFallback.Ordinary
