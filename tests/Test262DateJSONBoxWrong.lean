import Test262DateJSONBox
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONBox.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONBox.lexAll s | none
  let c ← DateJSONBox.parse ts
  return DateJSONBox.check c

theorem wrong_null : checked r#"var use = Date.prototype.toJSON;
assert.sameValue(use.call({get toISOString() {throw new Test262Error();}, valueOf:function(){ return -Infinity; }}), null);
var obj = new Number(NaN);
obj.toISOString = function(){ throw new Test262Error(); };
assert.sameValue(use.call(obj), undefined);
"# = some false := by kernel_rfl
theorem wrong_box : checked r#"var applyJSON = Date.prototype.toJSON;
this.toISOString = function(){ return false; };
assert.throws(TypeError, function(){applyJSON.call(null);});
assert.throws(TypeError, function(){applyJSON.call(undefined);});
Number.prototype.toISOString = function(){return 'mapped';};
assert.sameValue(applyJSON.call(72), false);
Symbol.prototype.toISOString = function(){return 34;};
assert.sameValue(applyJSON.call(Symbol()), 34);
"# = some false := by kernel_rfl
theorem stale : checked r#"var json = Date.prototype.toJSON;
Number.prototype.toISOString = function(){return 3;};
assert.sameValue(json.call(0), 3);
Number.prototype.toISOString = function(){return true;};
assert.sameValue(json.call(12), 3);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONBox.Wrong.wrong_null
#print axioms JsProof.Test262.DateJSONBox.Wrong.wrong_box
#print axioms JsProof.Test262.DateJSONBox.Wrong.stale

end JsProof.Test262.DateJSONBox.Wrong
