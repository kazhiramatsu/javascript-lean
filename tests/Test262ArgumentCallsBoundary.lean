import Test262ArgumentCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentCalls.Boundary

private def accepted (asyncFlag : Bool) (source : String) : Option Bool := do
  let .ok ts := ArgumentCalls.lexAll source | none
  let p ← parse ts
  return p.check asyncFlag

theorem empty_first : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(,42,);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem extra_comma : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,,);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem unknown_actual : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(f(),);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem trailing_effect : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42, x++,);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem extra_statement : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,);
assert.sameValue(callCount, 1); console.log(0);"# = none := by kernel_rfl

theorem unadmitted_formal : accepted false r#"var callCount = 0;
function ref(arguments) { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem wrong_receiver : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
C.ref(42,);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem wrong_next : accepted false r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,).next();
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem async_required : accepted true r#"var callCount = 0;
function ref() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 42); callCount = callCount + 1; }
ref(42,);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem missing_binding : accepted false r#"var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(...arr, 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem elided : accepted false r#"var arr = [1,,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(...arr, 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem spread_primitive : accepted false r#"var arr = [1,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(...1, 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem split_ellipsis : accepted false r#"var arr = [1,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(.. .arr, 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem inline_gap : accepted false r#"var arr = [1,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(...[1,,2], 4, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem wrong_order : accepted false r#"var arr = [1,2,]; var callCount = 0;
var obj = { method() { assert.sameValue(arguments.length, 5); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 4); assert.sameValue(arguments[3], 1); assert.sameValue(arguments[4], 2); callCount = callCount + 1; } };
obj.method(4, ...arr, ...arr,); var ref = obj.method;
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem wrong_target : accepted false r#"var callCount = 0;
class C { method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 'arg'); callCount = callCount + 1; } } var ref = C.method;
ref('arg',);
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem private_gap : accepted false r#"var callCount = 0;
var C = class { * # method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.#method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem wrong_getter : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem newline_getter : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return
this.#method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem static_mismatch : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } static get method() { return this.#method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem prototype_brand : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.#method; } };
C.prototype.method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem receiver_mismatch : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.#method; } };
C.method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem no_request : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.#method; } };
new C().method(...[1,2,],);
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem two_requests : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.#method; } };
new C().method(...[1,2,],).next().next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem extra_count : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 2; } get method() { return this.#method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem wrong_save : accepted false r#"var callCount = 0;
var obj = { *method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], null); callCount = callCount + 1; } };
obj.method(null,).next(); var ref = C.method;
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem repeated_request : accepted false r#"var callCount = 0;
var obj = { *method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], null); callCount = callCount + 1; } };
obj.method(null,).next(); obj.method(null).next();
assert.sameValue(callCount, 1);"# = none := by kernel_rfl

theorem async_gap : accepted true r#"var arr = [1,2,]; var callCount = 0;
async
function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; }
ref(1, ...arr,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = none := by kernel_rfl

theorem arrow_gap : accepted true r#"var arr = [1,2,]; var callCount = 0;
async function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; }
ref(1, ...arr,).next().then(()
=> { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = none := by kernel_rfl

theorem drop_reject : accepted true r#"var arr = [1,2,]; var callCount = 0;
async function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; }
ref(1, ...arr,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE);"# = none := by kernel_rfl

theorem missing_next : accepted true r#"var arr = [1,2,]; var callCount = 0;
async function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; }
ref(1, ...arr,).then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem sync_required : accepted false r#"var arr = [1,2,]; var callCount = 0;
async function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; }
ref(1, ...arr,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem swallowed_failure : accepted true r#"var callCount = 7;
async function* ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref().next().then(() => { assert.sameValue(callCount, 8); }).then($DONE, () => {});"# = none := by kernel_rfl

theorem wrong_count : accepted true r#"var callCount = 7;
async function* ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref().next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem method_newline : accepted true r#"var callCount = 0;
class C { async
*method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], undefined); callCount = callCount + 1; } }
C.prototype.method(undefined,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = none := by kernel_rfl

theorem call_twice : accepted true r#"var callCount = 0;
class C { async *method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 'ok'); callCount = callCount + 1; } } var ref = C.prototype.method;
ref('ok',).next().next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = none := by kernel_rfl

#print axioms JsProof.Test262.ArgumentCalls.Boundary.empty_first
#print axioms JsProof.Test262.ArgumentCalls.Boundary.extra_comma
#print axioms JsProof.Test262.ArgumentCalls.Boundary.unknown_actual
#print axioms JsProof.Test262.ArgumentCalls.Boundary.trailing_effect
#print axioms JsProof.Test262.ArgumentCalls.Boundary.extra_statement
#print axioms JsProof.Test262.ArgumentCalls.Boundary.unadmitted_formal
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_receiver
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_next
#print axioms JsProof.Test262.ArgumentCalls.Boundary.async_required
#print axioms JsProof.Test262.ArgumentCalls.Boundary.missing_binding
#print axioms JsProof.Test262.ArgumentCalls.Boundary.elided
#print axioms JsProof.Test262.ArgumentCalls.Boundary.spread_primitive
#print axioms JsProof.Test262.ArgumentCalls.Boundary.split_ellipsis
#print axioms JsProof.Test262.ArgumentCalls.Boundary.inline_gap
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_order
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_target
#print axioms JsProof.Test262.ArgumentCalls.Boundary.private_gap
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_getter
#print axioms JsProof.Test262.ArgumentCalls.Boundary.newline_getter
#print axioms JsProof.Test262.ArgumentCalls.Boundary.static_mismatch
#print axioms JsProof.Test262.ArgumentCalls.Boundary.prototype_brand
#print axioms JsProof.Test262.ArgumentCalls.Boundary.receiver_mismatch
#print axioms JsProof.Test262.ArgumentCalls.Boundary.no_request
#print axioms JsProof.Test262.ArgumentCalls.Boundary.two_requests
#print axioms JsProof.Test262.ArgumentCalls.Boundary.extra_count
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_save
#print axioms JsProof.Test262.ArgumentCalls.Boundary.repeated_request
#print axioms JsProof.Test262.ArgumentCalls.Boundary.async_gap
#print axioms JsProof.Test262.ArgumentCalls.Boundary.arrow_gap
#print axioms JsProof.Test262.ArgumentCalls.Boundary.drop_reject
#print axioms JsProof.Test262.ArgumentCalls.Boundary.missing_next
#print axioms JsProof.Test262.ArgumentCalls.Boundary.sync_required
#print axioms JsProof.Test262.ArgumentCalls.Boundary.swallowed_failure
#print axioms JsProof.Test262.ArgumentCalls.Boundary.wrong_count
#print axioms JsProof.Test262.ArgumentCalls.Boundary.method_newline
#print axioms JsProof.Test262.ArgumentCalls.Boundary.call_twice

end JsProof.Test262.ArgumentCalls.Boundary
