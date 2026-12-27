import Test262Reflexivity
import Test262AsyncBinding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.Destructuring.Closures

-- A parameter named x must never become the environment of an outer
-- function, getter or iterator method. All examples must still parse.
def accepted (later : Bool) (body : String) : Option Bool := do
  if later then
    let .ok ts := AsyncBinding.lexAll body | none
    return (← AsyncBinding.parse ts).check false
  let .ok ts := lexAll body | none
  return (← parse ts).check false

theorem outside_async : accepted true r#"function helper(){ return x; } var callCount = 0; async function* f([x, y = helper()]) { assert.sameValue(y,1); callCount += 1; } f([1]).next().then(() => {assert.sameValue(callCount,1);}).then($DONE,$DONE);"# = some false := by kernel_rfl

theorem outside_sync : accepted false r#"function helper(){ return x; } var callCount = 0; function f([x, y = helper()]) { assert.sameValue(y,1); callCount += 1; } f([1]);"# = some false := by kernel_rfl

theorem getter_async : accepted true r#"var obj = { get y(){ return x; } }; var callCount = 0; async function* f([x, {y}]) { assert.sameValue(y,1); callCount += 1; } f([1,obj]).next().then(() => {assert.sameValue(callCount,1);}).then($DONE,$DONE);"# = some false := by kernel_rfl

theorem getter_sync : accepted false r#"var obj = { get y(){ return x; } }; var callCount = 0; function f([x, {y}]) { assert.sameValue(y,1); callCount += 1; } f([1,obj]);"# = some false := by kernel_rfl

theorem iterator_async : accepted true r#"var iter = {}; iter[Symbol.iterator] = function(){return { next: function(){return {value:x,done:false};} };}; var callCount = 0; async function* f([x, [y]]) { assert.sameValue(y,1); callCount += 1; } f([1,iter]).next().then(() => {assert.sameValue(callCount,1);}).then($DONE,$DONE);"# = some false := by kernel_rfl

theorem iterator_sync : accepted false r#"var iter = {}; iter[Symbol.iterator] = function(){return { next: function(){return {value:x,done:false};} };}; var callCount = 0; function f([x, [y]]) { assert.sameValue(y,1); callCount += 1; } f([1,iter]);"# = some false := by kernel_rfl

theorem result_async : accepted true r#"var iter = {}; iter[Symbol.iterator] = function(){return { next: function(){return x;} };}; var callCount = 0; async function* f([x, [y]]) { assert.sameValue(y,1); callCount += 1; } f([{value:1,done:false},iter]).next().then(() => {assert.sameValue(callCount,1);}).then($DONE,$DONE);"# = some false := by kernel_rfl

theorem result_sync : accepted false r#"var iter = {}; iter[Symbol.iterator] = function(){return { next: function(){return x;} };}; var callCount = 0; function f([x, [y]]) { assert.sameValue(y,1); callCount += 1; } f([{value:1,done:false},iter]);"# = some false := by kernel_rfl

end JsProof.Test262.Destructuring.Closures

#print axioms JsProof.Test262.Destructuring.Closures.outside_async
#print axioms JsProof.Test262.Destructuring.Closures.outside_sync
#print axioms JsProof.Test262.Destructuring.Closures.getter_async
#print axioms JsProof.Test262.Destructuring.Closures.getter_sync
#print axioms JsProof.Test262.Destructuring.Closures.iterator_async
#print axioms JsProof.Test262.Destructuring.Closures.iterator_sync
#print axioms JsProof.Test262.Destructuring.Closures.result_async
#print axioms JsProof.Test262.Destructuring.Closures.result_sync
