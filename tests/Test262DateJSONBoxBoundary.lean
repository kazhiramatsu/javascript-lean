import Test262DateJSONBox
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONBox.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateJSONBox.lexAll s | return false
  return (DateJSONBox.parse ts).isSome

theorem excluded_jump : admitted r#"var applyJSON = Date.prototype.toJSON;
this.toISOString = function(){ return false; };
assert.throws(TypeError, function(){applyJSON.call(null);});
assert.throws(TypeError, function(){applyJSON.call(undefined);});
Number.prototype.toISOString = function(){return 'mapped';};
assert.sameValue(applyJSON.call(72), 'mapped');
Symbol.prototype.toISOString = function(){return
34;};
assert.sameValue(applyJSON.call(Symbol()), 34);
"# = false := by kernel_rfl
theorem excluded_twice : admitted r#"var applyJSON = Date.prototype.toJSON;
this.toISOString = function(){ return false; };
assert.throws(TypeError, function(){applyJSON.call(null);});
assert.throws(TypeError, function(){applyJSON.call(undefined);});
Number.prototype.toISOString = function(){return 'mapped';};
assert.sameValue(applyJSON.call(72), 'mapped');
Symbol.prototype.toISOString = function(){return 34;};
assert.sameValue(applyJSON.call(Symbol()), 34);
assert.sameValue(applyJSON.call(Symbol()),34);"# = false := by kernel_rfl
theorem excluded_mutable : admitted r#"var applyJSON = Date.prototype.toJSON;
this.toISOString = function(){ return false; };
assert.throws(TypeError, function(){applyJSON.call(null);});
assert.throws(TypeError, function(){applyJSON.call(undefined);});
Number.prototype.toISOString = function(){return 'mapped';};
assert.sameValue(applyJSON.call(72), 'mapped');
Symbol.toISOString = function(){return 34;};
assert.sameValue(applyJSON.call(Symbol()), 34);
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var use = Date.prototype.toJSON;
assert.sameValue(use.call({get toISOString() {throw new Test262Error();}, valueOf:function(){ return -Infinity; }}), null);
var use = new Number(NaN);
use.toISOString = function(){ throw new Test262Error(); };
assert.sameValue(use.call(use), null);
"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"var use = Date.prototype.toJSON;
assert.sameValue(use.call({get toISOString() {throw new Test262Error();}, valueOf:function(){ return 12; }}), null);
var obj = new Number(NaN);
obj.toISOString = function(){ throw new Test262Error(); };
assert.sameValue(use.call(obj), null);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONBox.Boundary.excluded_jump
#print axioms JsProof.Test262.DateJSONBox.Boundary.excluded_twice
#print axioms JsProof.Test262.DateJSONBox.Boundary.excluded_mutable
#print axioms JsProof.Test262.DateJSONBox.Boundary.excluded_alias
#print axioms JsProof.Test262.DateJSONBox.Boundary.excluded_unsupported

end JsProof.Test262.DateJSONBox.Boundary
