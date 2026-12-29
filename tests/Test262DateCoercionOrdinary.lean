import Test262DateCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCoercion.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCoercion.lexAll s | none
  let c ← DateCoercion.parse ts
  return DateCoercion.check c

theorem chain : checked r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
current = false;
assert.sameValue(new Date(data).getTime(), 0, "returned");
current = Symbol.toPrimitive;
assert.throws(TypeError, function(){new Date(data);}, "symbol");
current = "2000-02-29T00:00Z";
assert.sameValue(new Date(data).valueOf(), 951782400000, "returned");
current = undefined;
assert.sameValue(new Date(data).getTime(), NaN, "returned");
current = null;
assert.sameValue(new Date(data).getTime(), 0, "returned");
current = -2.7;
assert.sameValue(new Date(data).getTime(), -2, "returned");
"# = some true := by kernel_rfl
theorem literal : checked r#"var arg = {};
arg[Symbol.toPrimitive] = function(){return "1969-12-31T23:59:59.999Z";};
assert.sameValue(new Date(arg).getTime(), -1);
"# = some true := by kernel_rfl
theorem symbol : checked r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
current = Symbol.toPrimitive;
assert.throws(TypeError, function(){new Date(data);}, "symbol");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateCoercion.Ordinary.chain
#print axioms JsProof.Test262.DateCoercion.Ordinary.literal
#print axioms JsProof.Test262.DateCoercion.Ordinary.symbol

end JsProof.Test262.DateCoercion.Ordinary
