import Test262DateCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCoercion.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCoercion.lexAll s | none
  let c ← DateCoercion.parse ts
  return DateCoercion.check c

theorem signed_zero : checked r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
current = -0;
assert.sameValue(new Date(data).getTime(), -0, "returned");
"# = some false := by kernel_rfl
theorem last : checked r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
current = true;
assert.sameValue(new Date(data).valueOf(), 1, "returned");
current = false;
assert.sameValue(new Date(data).getTime(), 1, "returned");
"# = some false := by kernel_rfl
theorem class_error : checked r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
current = Symbol.toPrimitive;
assert.throws(RangeError, function(){new Date(data);}, "symbol");
"# = some false := by kernel_rfl
theorem instant : checked r#"var arg = {};
arg[Symbol.toPrimitive] = function(){return "1969-12-31T23:59:59.999Z";};
assert.sameValue(new Date(arg).getTime(), 1);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateCoercion.Wrong.signed_zero
#print axioms JsProof.Test262.DateCoercion.Wrong.last
#print axioms JsProof.Test262.DateCoercion.Wrong.class_error
#print axioms JsProof.Test262.DateCoercion.Wrong.instant

end JsProof.Test262.DateCoercion.Wrong
