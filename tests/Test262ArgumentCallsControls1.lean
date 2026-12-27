import Test262ArgumentCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentCalls.Controls1

private def accepted (asyncFlag : Bool) (source : String) : Option Bool := do
  let .ok ts := ArgumentCalls.lexAll source | none
  let p ← parse ts
  return p.check asyncFlag

theorem trailing_ok : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem trailing_changed : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem empty_spread_ok : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref(...[],);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem empty_spread_changed : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); callCount = callCount + 1; }
ref(...[],);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem dense_ok : accepted false r#"var callCount = 0;
var ref; ref = function() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 3); callCount = callCount + 1; };
ref(...[1,2],3,);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem dense_changed : accepted false r#"var callCount = 0;
var ref; ref = function() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 999); callCount = callCount + 1; };
ref(...[1,2],3,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem multiple_spreads_ok : accepted false r#"var arr = [1,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(...arr, 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem multiple_spreads_changed : accepted false r#"var arr = [1,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 999); callCount = callCount + 1; } };
obj.method(...arr, 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem undefined_arg_ok : accepted false r#"var callCount = 0;
class C { static method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], undefined); assert.sameValue(arguments[1], null); callCount = callCount + 1; } }
C.method(undefined, null,);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem undefined_arg_changed : accepted false r#"var callCount = 0;
class C { static method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], undefined); assert.sameValue(arguments[1], 999); callCount = callCount + 1; } }
C.method(undefined, null,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem out_of_range_ok : accepted false r#"var callCount = 0;
class C { method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], false); assert.sameValue(arguments[1], true); assert.sameValue(arguments[2], undefined); callCount = callCount + 1; } }
C.prototype.method(false,true,);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem out_of_range_changed : accepted false r#"var callCount = 0;
class C { method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], false); assert.sameValue(arguments[1], 999); assert.sameValue(arguments[2], undefined); callCount = callCount + 1; } }
C.prototype.method(false,true,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem saved_ref_ok : accepted false r#"var callCount = 0;
class C { method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 'arg'); callCount = callCount + 1; } } var ref = C.prototype.method;
ref('arg',);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem saved_ref_changed : accepted false r#"var callCount = 0;
class C { method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 'arg'); callCount = callCount + 1; } } var ref = C.prototype.method;
ref('arg',);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem hidden_ok : accepted false r#"var arr = [1,2,]; var callCount = 0;
class C { #method() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 42); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; } get method() { return this.#method; } }
new C().method(42,...arr,);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem hidden_changed : accepted false r#"var arr = [1,2,]; var callCount = 0;
class C { #method() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 42); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 999); callCount = callCount + 1; } get method() { return this.#method; } }
new C().method(42,...arr,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem hidden_class_ok : accepted false r#"var callCount = 0;
class C { static #method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], true); callCount = callCount + 1; } static get method() { return this.#method; } }
C.method(...[],true,);
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem hidden_class_changed : accepted false r#"var callCount = 0;
class C { static #method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], true); callCount = callCount + 1; } static get method() { return this.#method; } }
C.method(...[],true,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentCalls.Controls1.trailing_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.trailing_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.empty_spread_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.empty_spread_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.dense_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.dense_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.multiple_spreads_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.multiple_spreads_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.undefined_arg_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.undefined_arg_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.out_of_range_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.out_of_range_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.saved_ref_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.saved_ref_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.hidden_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.hidden_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls1.hidden_class_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls1.hidden_class_changed

end JsProof.Test262.ArgumentCalls.Controls1
