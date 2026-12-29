import Test262DateCoercion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCoercion.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateCoercion.lexAll s | return false
  return (DateCoercion.parse ts).isSome

theorem excluded_early : admitted r#"var arg = {};
arg[Symbol.toPrimitive] = function(){return /*
*/"1969-12-31T23:59:59.999Z";};
assert.sameValue(new Date(arg).getTime(), -1);
"# = false := by kernel_rfl
theorem excluded_arguments_shadow : admitted r#"var data = {};
var arguments;
data[Symbol.toPrimitive] = function(){ return arguments; };
arguments = true;
assert.sameValue(new Date(data).valueOf(), 1, "returned");
"# = false := by kernel_rfl
theorem excluded_redefine : admitted r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
var current = true;
assert.sameValue(new Date(data).valueOf(), 1, "returned");
"# = false := by kernel_rfl
theorem excluded_date_shadow : admitted r#"var Date = {};
var current;
Date[Symbol.toPrimitive] = function(){ return current; };
current = true;
assert.sameValue(new Date(Date).valueOf(), 1, "returned");
"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
current = true;
assert.sameValue(new Date(current).valueOf(), 1, "returned");
"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"var data = {};
var current;
data[Symbol.toStringTag] = function(){ return current; };
current = true;
assert.sameValue(new Date(data).valueOf(), 1, "returned");
"# = false := by kernel_rfl
theorem excluded_absent : admitted r#"var data = {};
var current;
data[Symbol.toPrimitive] = function(){ return current; };
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_early
#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_arguments_shadow
#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_redefine
#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_date_shadow
#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_other
#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_hook
#print axioms JsProof.Test262.DateCoercion.Boundary.excluded_absent

end JsProof.Test262.DateCoercion.Boundary
