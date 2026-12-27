import Test262AsyncNative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncNative.Tests


def accepted (s : String) : Bool :=
  match lexAll s with
  | .ok ts =>
    match parse ts with
    | some p => check p
    | none => false
  | _ => false

theorem wrapped : accepted
    "assert.throws(TypeError,function(){Function.prototype.toString.call(new Proxy({},{}));},'proxy');" =
    true := by kernel_rfl

theorem withHint : accepted
    "var obj={toString:Function.prototype.toString};assert.throws(TypeError,function(){String(obj);});" =
    true := by kernel_rfl

theorem callableTarget : accepted
    "assert.throws(TypeError,function(){Function.prototype.toString.call(new Proxy(function(){},{}));});" =
    false := by kernel_rfl

theorem callableProxy : stringify (.obj (.proxy (.captured [97]))) = .native none :=
  (proxy_iff _).mpr rfl

theorem twoLevels : stringify (.obj (.proxy (.proxy .ordinary))) = .typeError :=
  error_iff.mpr rfl

theorem replacement : accepted
    "var obj={toString:Object.prototype.toString};assert.throws(TypeError,function(){String(obj);});" =
    false := by kernel_rfl

theorem changedType : accepted
    "assert.throws(Error,function(){Function.prototype.toString.call(null);});" =
    false := by kernel_rfl

theorem ignoredCall : accepted
    "assert.throws(TypeError,function(){Function.prototype.toString.call({});foo();});" =
    false := by kernel_rfl

theorem trailing : accepted
    "assert.throws(TypeError,function(){Function.prototype.toString.call({});});undefined;" =
    false := by kernel_rfl

end JsProof.Test262.AsyncNative.Tests

#print axioms JsProof.Test262.AsyncNative.Obj
#print axioms JsProof.Test262.AsyncNative.Obj.callable
#print axioms JsProof.Test262.AsyncNative.Receiver
#print axioms JsProof.Test262.AsyncNative.Receiver.callable
#print axioms JsProof.Test262.AsyncNative.Result
#print axioms JsProof.Test262.AsyncNative.stringify
#print axioms JsProof.Test262.AsyncNative.error_iff
#print axioms JsProof.Test262.AsyncNative.proxy_iff
#print axioms JsProof.Test262.AsyncNative.proxy_no_source
#print axioms JsProof.Test262.AsyncNative.Path
#print axioms JsProof.Test262.AsyncNative.Event
#print axioms JsProof.Test262.AsyncNative.Path.receiver
#print axioms JsProof.Test262.AsyncNative.Path.enter
#print axioms JsProof.Test262.AsyncNative.run
#print axioms JsProof.Test262.AsyncNative.observe
#print axioms JsProof.Test262.AsyncNative.observed_iff
#print axioms JsProof.Test262.AsyncNative.no_fallback
#print axioms JsProof.Test262.AsyncNative.Tokens
#print axioms JsProof.Test262.AsyncNative.lexAll
#print axioms JsProof.Test262.AsyncNative.primitiveOrObject
#print axioms JsProof.Test262.AsyncNative.harness
#print axioms JsProof.Test262.AsyncNative.method
#print axioms JsProof.Test262.AsyncNative.tail
#print axioms JsProof.Test262.AsyncNative.direct
#print axioms JsProof.Test262.AsyncNative.convert
#print axioms JsProof.Test262.AsyncNative.parse
#print axioms JsProof.Test262.AsyncNative.check
#print axioms JsProof.Test262.AsyncNative.Pass
#print axioms JsProof.Test262.AsyncNative.pass
#print axioms JsProof.Test262.AsyncNative.Pass.replay
#print axioms JsProof.Test262.AsyncNative.Tests.wrapped
#print axioms JsProof.Test262.AsyncNative.Tests.withHint
#print axioms JsProof.Test262.AsyncNative.Tests.callableTarget
#print axioms JsProof.Test262.AsyncNative.Tests.callableProxy
#print axioms JsProof.Test262.AsyncNative.Tests.twoLevels
#print axioms JsProof.Test262.AsyncNative.Tests.replacement
#print axioms JsProof.Test262.AsyncNative.Tests.changedType
#print axioms JsProof.Test262.AsyncNative.Tests.ignoredCall
#print axioms JsProof.Test262.AsyncNative.Tests.trailing
