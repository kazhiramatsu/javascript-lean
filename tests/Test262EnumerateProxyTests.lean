import Test262EnumerateProxyClaims
import Test262Reflexivity

/-!
Synthetic Script regressions. Check duplicates, hidden and symbol keys, exact catch types, and the order of returned projections.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateProxy
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input Atom Command World Context Trace)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Enumerate.proxied
#print axioms JsProof.Objects.Enumerate.Trapped.abrupt
#print axioms JsProof.Objects.Enumerate.Trapped.invalid
#print axioms JsProof.Objects.Enumerate.Returned.accepted
#print axioms JsProof.Objects.Enumerate.Returned.rejected
#print axioms JsProof.Objects.Enumerate.Returned.duplicate
#print axioms JsProof.Objects.Enumerate.Returned.omitted
#print axioms JsProof.Objects.Enumerate.Returned.closed
#print axioms JsProof.Objects.Enumerate.walk_forwarded
#print axioms JsProof.Objects.Enumerate.projected
#print axioms JsProof.Objects.Enumerate.projected_normal
#print axioms JsProof.Test262.EnumerateProxy.lexAll
#print axioms JsProof.Test262.EnumerateProxy.parse
#print axioms JsProof.Test262.EnumerateProxy.Program.check
#print axioms JsProof.Test262.EnumerateProxy.pass
#print axioms JsProof.Test262.EnumerateProxy.construct
#print axioms JsProof.Test262.EnumerateProxy.Body.evaluate
#print axioms JsProof.Test262.EnumerateProxy.Call.hooks
#print axioms JsProof.Test262.EnumerateProxy.Reply.convert
#print axioms JsProof.Test262.EnumerateProxy.finish
#print axioms JsProof.Test262.EnumerateProxy.prepare_iff
#print axioms JsProof.Test262.EnumerateProxy.Ready.trapped
#print axioms JsProof.Test262.EnumerateProxy.Call.reply
#print axioms JsProof.Test262.EnumerateProxy.run_iff
#print axioms JsProof.Test262.EnumerateProxy.Successful.unique
#print axioms JsProof.Test262.EnumerateProxy.check_iff
#print axioms JsProof.Test262.EnumerateProxy.Body.preserves
#print axioms JsProof.Test262.EnumerateProxy.Ready.target
#print axioms JsProof.Test262.EnumerateProxy.Ready.forwards
#print axioms JsProof.Test262.EnumerateProxy.Ready.returned
#print axioms JsProof.Test262.EnumerateProxy.Ready.invalid
#print axioms JsProof.Test262.EnumerateProxy.Ready.thrown
#print axioms JsProof.Test262.EnumerateProxy.Ready.rejected
#print axioms JsProof.Test262.EnumerateProxy.Ready.projected
#print axioms JsProof.Test262.EnumerateProxy.Ready.failed
#print axioms JsProof.Test262.EnumerateProxy.Ready.typeError_iff
#print axioms JsProof.Test262.EnumerateProxy.Successful.caught
#print axioms JsProof.Test262.EnumerateProxy.Successful.raised
#print axioms JsProof.Test262.EnumerateProxy.Pass.calls

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "var s = Symbol(); var p = new Proxy({}, {ownKeys:function(){return [s,s];}}); assert.throws(TypeError,function(){Object.getOwnPropertyNames(p);});" = true := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return ['a','a'];}}); assert.throws(TypeError,function(){Object.getOwnPropertySymbols(p);});" = true := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){Reflect.ownKeys(p);});" = true := by kernel_rfl
example : accepts "var o = {}; Object.defineProperty(o,'p',{value:0}); var p = new Proxy(o,{ownKeys:function(){return [];}}); assert.throws(TypeError,function(){Object.keys(p);});" = true := by kernel_rfl
example : accepts "var o = {}; Object.defineProperty(o,'p',{value:0}); var p = new Proxy(o,{ownKeys:function(){return ['p'];}}); Object.preventExtensions(o); var r = Object.keys(p); assert.sameValue(r.length,0);" = true := by kernel_rfl
example : accepts "var p = new Proxy({a:1},{ownKeys:function(){return ['b'];}}); assert.compareArray(Object.getOwnPropertyNames(p), ['b']);" = true := by kernel_rfl
example : accepts "var p = new Proxy({a:1},{ownKeys:function(){return ['b'];}}); assert.compareArray(Object.keys(p), []);" = true := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return [0];}}); assert.throws(TypeError,function(){Object.keys(p);});" = true := by kernel_rfl
example : accepts "var s = Symbol('x'); var t = Symbol('x'); var p = new Proxy({}, {ownKeys:function(){return [t,'x',s];}}); assert.compareArray(Object.getOwnPropertySymbols(p),[t,s]);" = true := by kernel_rfl
example : accepts "var p = new Proxy({a:1,b:2}, {ownKeys:function(){return ['b','a'];}}); assert.compareArray(Object.values(p), [2,1]);" = true := by kernel_rfl
example : accepts "var o={a:1,b:2}; var p = new Proxy(o, {ownKeys:function(){return ['b','a'];}}); Object.preventExtensions(o); var r=Object.entries(p); assert.sameValue(r.length,2);" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var p = new Proxy({a:1},{ownKeys:function(){return [];}}); assert.throws(TypeError,function(){Object.getOwnPropertyNames(p);});" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){throw new Test262Error();}}); assert.throws(TypeError,function(){Reflect.ownKeys(p);});" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return [1];}}); assert.throws(Test262Error,function(){Object.keys(p);});" = false := by kernel_rfl
example : accepts "var s = Symbol(); var t = Symbol(); var p = new Proxy({}, {ownKeys:function(){return [s,t];}}); assert.throws(TypeError,function(){Reflect.ownKeys(p);});" = false := by kernel_rfl
example : accepts "var o={a:1}; var p = new Proxy(o,{ownKeys:function(){return ['a'];}}); Object.preventExtensions(o); var r=Object.keys(p); assert.sameValue(r.length,0);" = false := by kernel_rfl
example : accepts "var p = new Proxy({a:1,b:2},{ownKeys:function(){return ['b','a'];}}); assert.compareArray(Object.keys(p), ['a','b']);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var p = new Proxy({}, {ownKeys:function(){throw\nnew Test262Error();}}); assert.throws(Test262Error,function(){Reflect.ownKeys(p);});" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return ['f' 'f'];}}); assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var p = new Proxy({}, {ownKeys:function(){return\n['f','f'];}}); assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return [,'x'];}}); assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return 'y';}}); assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return ['x','x'];}}); assert.throws(TypeError,function(){Object.keys(q);});" = false := by kernel_rfl
example : accepts "var Proxy = {}; var p = new Proxy({}, {ownKeys:function(){return [1];}}); assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl
example : accepts "var o = {}; var p = new Proxy(o,{ownKeys:function(){return [];}}); Object.preventExtensions(p); var r=Object.keys(p); assert.sameValue(r.length,0);" = false := by kernel_rfl
example : accepts "var o = {}; var p = new Proxy(o,{ownKeys:function(){return [];},get:function(){return 3;}}); var r=Object.keys(p); assert.sameValue(r.length,0);" = false := by kernel_rfl
example : accepts "var p = new Proxy({},{ownKeys:function(){return [1];}}); assert.throws(TypeError,function(){Object.keys(p);}); assert(false);" = false := by kernel_rfl
example : accepts "var p = new Proxy({}, {ownKeys:function(){return [missing];}}); assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl

end Tests
end JsProof.Test262.EnumerateProxy
