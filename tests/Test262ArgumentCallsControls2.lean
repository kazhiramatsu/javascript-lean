import Test262ArgumentCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentCalls.Controls2

private def accepted (asyncFlag : Bool) (source : String) : Option Bool := do
  let .ok ts := ArgumentCalls.lexAll source | none
  let p ← parse ts
  return p.check asyncFlag

theorem repeated_ok : accepted false r#"var arr = [1,2,]; var callCount = 0;
function* ref() { assert.sameValue(arguments.length, 4); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 1); assert.sameValue(arguments[3], 2); callCount = callCount + 1; }
ref(...arr,...arr,).next();
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem repeated_changed : accepted false r#"var arr = [1,2,]; var callCount = 0;
function* ref() { assert.sameValue(arguments.length, 4); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); assert.sameValue(arguments[2], 1); assert.sameValue(arguments[3], 999); callCount = callCount + 1; }
ref(...arr,...arr,).next();
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem request_ok : accepted false r#"var callCount = 0;
var obj = { *method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], null); callCount = callCount + 1; } };
obj.method(null,).next(); var ref = obj.method;
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem request_changed : accepted false r#"var callCount = 0;
var obj = { *method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], null); callCount = callCount + 1; } };
obj.method(null,).next(); var ref = obj.method;
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem forward_ok : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 2); callCount = callCount + 1; } get method() { return this.#method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = some true := by kernel_rfl

theorem forward_changed : accepted false r#"var callCount = 0;
var C = class { *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 999); callCount = callCount + 1; } get method() { return this.#method; } };
new C().method(...[1,2,],).next();
assert.sameValue(callCount, 1);"# = some false := by kernel_rfl

theorem await_work_ok : accepted true r#"var arr = [1,2,]; var callCount = 0;
async function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 2); callCount = callCount + 1; }
ref(1, ...arr,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some true := by kernel_rfl

theorem await_work_changed : accepted true r#"var arr = [1,2,]; var callCount = 0;
async function* ref() { assert.sameValue(arguments.length, 3); assert.sameValue(arguments[0], 1); assert.sameValue(arguments[1], 1); assert.sameValue(arguments[2], 999); callCount = callCount + 1; }
ref(1, ...arr,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem async_instance_ok : accepted true r#"var callCount = 0;
class C { async *method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], undefined); callCount = callCount + 1; } }
C.prototype.method(undefined,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some true := by kernel_rfl

theorem async_instance_changed : accepted true r#"var callCount = 0;
class C { async *method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], undefined); callCount = callCount + 1; } }
C.prototype.method(undefined,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem async_saved_ok : accepted true r#"var callCount = 0;
class C { async *method() { assert.sameValue(arguments.length, 1); assert.sameValue(arguments[0], 'ok'); callCount = callCount + 1; } } var ref = C.prototype.method;
ref('ok',).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some true := by kernel_rfl

theorem async_saved_changed : accepted true r#"var callCount = 0;
class C { async *method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 'ok'); callCount = callCount + 1; } } var ref = C.prototype.method;
ref('ok',).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem async_static_ok : accepted true r#"var callCount = 0;
class C { static async *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 3); assert.sameValue(arguments[1], 4); callCount = callCount + 1; } static get method() { return this.#method; } }
C.method(3,4,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some true := by kernel_rfl

theorem async_static_changed : accepted true r#"var callCount = 0;
class C { static async *#method() { assert.sameValue(arguments.length, 2); assert.sameValue(arguments[0], 3); assert.sameValue(arguments[1], 999); callCount = callCount + 1; } static get method() { return this.#method; } }
C.method(3,4,).next().then(() => { assert.sameValue(callCount, 1); }).then($DONE, $DONE);"# = some false := by kernel_rfl

theorem nonzero_ok : accepted false r#"var callCount = 7;
function ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref();
assert.sameValue(callCount, 8);"# = some true := by kernel_rfl

theorem nonzero_changed : accepted false r#"var callCount = 7;
function ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref();
assert.sameValue(callCount, 9);"# = some false := by kernel_rfl

theorem async_count_ok : accepted true r#"var callCount = 7;
async function* ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref().next().then(() => { assert.sameValue(callCount, 8); }).then($DONE, $DONE);"# = some true := by kernel_rfl

theorem async_count_changed : accepted true r#"var callCount = 7;
async function* ref() { assert.sameValue(arguments.length, 0); callCount = callCount + 1; }
ref().next().then(() => { assert.sameValue(callCount, 9); }).then($DONE, $DONE);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentCalls.Controls2.repeated_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.repeated_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.request_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.request_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.forward_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.forward_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.await_work_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.await_work_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_instance_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_instance_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_saved_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_saved_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_static_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_static_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.nonzero_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.nonzero_changed
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_count_ok
#print axioms JsProof.Test262.ArgumentCalls.Controls2.async_count_changed

end JsProof.Test262.ArgumentCalls.Controls2
