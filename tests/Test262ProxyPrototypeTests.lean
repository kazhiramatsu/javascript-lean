import Test262ProxyPrototypeFacts
import Test262Reflexivity

/-!
Synthetic Script regressions. Probe nested operations and abrupt order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProxyPrototype.lexAll
#print axioms JsProof.Test262.ProxyPrototype.parse
#print axioms JsProof.Test262.ProxyPrototype.scan
#print axioms JsProof.Test262.ProxyPrototype.Read.methodBody
#print axioms JsProof.Test262.ProxyPrototype.Read.assertion
#print axioms JsProof.Test262.ProxyPrototype.Read.throws
#print axioms JsProof.Test262.ProxyPrototype.World.ordinary
#print axioms JsProof.Test262.ProxyPrototype.World.wrap
#print axioms JsProof.Test262.ProxyPrototype.World.term
#print axioms JsProof.Test262.ProxyPrototype.setParent
#print axioms JsProof.Test262.ProxyPrototype.effect
#print axioms JsProof.Test262.ProxyPrototype.effects
#print axioms JsProof.Test262.ProxyPrototype.call
#print axioms JsProof.Test262.ProxyPrototype.direct
#print axioms JsProof.Test262.ProxyPrototype.validate
#print axioms JsProof.Test262.ProxyPrototype.prototypeCheck
#print axioms JsProof.Test262.ProxyPrototype.extensibleCheck
#print axioms JsProof.Test262.ProxyPrototype.select
#print axioms JsProof.Test262.ProxyPrototype.layer
#print axioms JsProof.Test262.ProxyPrototype.Layer
#print axioms JsProof.Test262.ProxyPrototype.drive
#print axioms JsProof.Test262.ProxyPrototype.runMethod
#print axioms JsProof.Test262.ProxyPrototype.Executed
#print axioms JsProof.Test262.ProxyPrototype.query
#print axioms JsProof.Test262.ProxyPrototype.invoke
#print axioms JsProof.Test262.ProxyPrototype.Invoked
#print axioms JsProof.Test262.ProxyPrototype.walk
#print axioms JsProof.Test262.ProxyPrototype.instanceOf
#print axioms JsProof.Test262.ProxyPrototype.evaluate
#print axioms JsProof.Test262.ProxyPrototype.Evaluated
#print axioms JsProof.Test262.ProxyPrototype.step
#print axioms JsProof.Test262.ProxyPrototype.Step
#print axioms JsProof.Test262.ProxyPrototype.Ran
#print axioms JsProof.Test262.ProxyPrototype.Program.run
#print axioms JsProof.Test262.ProxyPrototype.Program.check
#print axioms JsProof.Test262.ProxyPrototype.Pass
#print axioms JsProof.Test262.ProxyPrototype.layer_iff
#print axioms JsProof.Test262.ProxyPrototype.runMethod_iff
#print axioms JsProof.Test262.ProxyPrototype.invoke_iff
#print axioms JsProof.Test262.ProxyPrototype.evaluate_iff
#print axioms JsProof.Test262.ProxyPrototype.normal_iff
#print axioms JsProof.Test262.ProxyPrototype.raised_iff
#print axioms JsProof.Test262.ProxyPrototype.step_iff
#print axioms JsProof.Test262.ProxyPrototype.execute_iff
#print axioms JsProof.Test262.ProxyPrototype.Ran.unique
#print axioms JsProof.Test262.ProxyPrototype.check_iff
#print axioms JsProof.Test262.ProxyPrototype.pass
#print axioms JsProof.Test262.ProxyPrototype.proceed_more
#print axioms JsProof.Test262.ProxyPrototype.Extends.prototype
#print axioms JsProof.Test262.ProxyPrototype.Extends.extensible
#print axioms JsProof.Test262.ProxyPrototype.Extends.post
#print axioms JsProof.Test262.ProxyPrototype.Extends.layer
#print axioms JsProof.Test262.ProxyPrototype.one_more
#print axioms JsProof.Test262.ProxyPrototype.drive_more
#print axioms JsProof.Test262.ProxyPrototype.budgets_agree
#print axioms JsProof.Test262.ProxyPrototype.walk_more
#print axioms JsProof.Test262.ProxyPrototype.proceed_normal
#print axioms JsProof.Test262.ProxyPrototype.false_set
#print axioms JsProof.Test262.ProxyPrototype.false_prevent
#print axioms JsProof.Test262.ProxyPrototype.extensible_target
#print axioms JsProof.Test262.ProxyPrototype.abrupt_status
#print axioms JsProof.Test262.ProxyPrototype.abrupt_get
#print axioms JsProof.Test262.ProxyPrototype.matching_get
#print axioms JsProof.Test262.ProxyPrototype.mismatch_get
#print axioms JsProof.Test262.ProxyPrototype.set_stops
#print axioms JsProof.Test262.ProxyPrototype.set_order
#print axioms JsProof.Test262.ProxyPrototype.set_mismatch
#print axioms JsProof.Test262.ProxyPrototype.surface_difference
#print axioms JsProof.Test262.ProxyPrototype.changed
#print axioms JsProof.Test262.ProxyPrototype.rejected
#print axioms JsProof.Test262.ProxyPrototype.absent_link
#print axioms JsProof.Test262.ProxyPrototype.forwarded
#print axioms JsProof.Test262.ProxyPrototype.lookup_abrupt
#print axioms JsProof.Test262.ProxyPrototype.instance_abrupt
#print axioms JsProof.Test262.ProxyPrototype.instance_hit
#print axioms JsProof.Test262.ProxyPrototype.instance_end
#print axioms JsProof.Test262.ProxyPrototype.instance_step

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "var x={};var p=new Proxy(x,{setPrototypeOf:function(t,v){Object.setPrototypeOf(t,v);Object.preventExtensions(t);return true;}});var y={};assert.sameValue(Reflect.setPrototypeOf(p,y),true);assert.sameValue(Object.getPrototypeOf(x),y);assert.sameValue(Object.isExtensible(x),false);" = true := by kernel_rfl
example : accepts "var a={};var b={};var p=new Proxy(a,{setPrototypeOf:function(t,v){Object.setPrototypeOf(t,b);Object.preventExtensions(t);return true;}});assert.throws(TypeError,function(){Reflect.setPrototypeOf(p,null);});assert.sameValue(Object.getPrototypeOf(a),b);" = true := by kernel_rfl
example : accepts "var hit=0;var inner=new Proxy({},{isExtensible:function(t){hit+=1;throw new Test262Error();}});var outer=new Proxy(inner,{setPrototypeOf:function(t,v){return true;}});assert.throws(Test262Error,function(){Reflect.setPrototypeOf(outer,null);});assert.sameValue(hit,1);" = true := by kernel_rfl
example : accepts "var hit=0;var inner=new Proxy({},{isExtensible:function(t){hit+=1;throw new Test262Error();}});var outer=new Proxy(inner,{setPrototypeOf:function(t,v){return false;}});assert.sameValue(Reflect.setPrototypeOf(outer,null),false);assert.sameValue(hit,0);" = true := by kernel_rfl
example : accepts "var x={};var p=new Proxy(x,{setPrototypeOf:null});var y=Object.create(x);assert.sameValue(Reflect.setPrototypeOf(p,y),false);assert.throws(TypeError,function(){Object.setPrototypeOf(p,y);});" = true := by kernel_rfl
example : accepts "function Y(){}var a=Object.create(Y.prototype);var p=new Proxy(a,{});var q=new Proxy(p,{});assert(q instanceof Y);" = true := by kernel_rfl
example : accepts "var p=new Proxy({},{getPrototypeOf(){return false;}});assert.throws(TypeError,()=>{Object.getPrototypeOf(p);});" = true := by kernel_rfl
example : accepts "var a=[];var p=new Proxy(a,{getPrototypeOf:null});var q=new Proxy(p,{getPrototypeOf:undefined});assert.sameValue(Object.getPrototypeOf(q),Array.prototype);" = true := by kernel_rfl
example : accepts "var t={};var p=new Proxy(t,{setPrototypeOf(){return 0;}});assert.sameValue(Reflect.setPrototypeOf(p,null),false);assert.throws(TypeError,()=>{Object.setPrototypeOf(p,null)});" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var x={};var p=new Proxy(x,{setPrototypeOf:function(t,v){Object.setPrototypeOf(t,v);Object.preventExtensions(t);return true;}});var y={};assert.sameValue(Reflect.setPrototypeOf(p,y),true);assert.sameValue(Object.getPrototypeOf(x),y);assert.sameValue(Object.isExtensible(x),true);" = false := by kernel_rfl
example : accepts "var a={};var b={};var p=new Proxy(a,{setPrototypeOf:function(t,v){Object.setPrototypeOf(t,b);Object.preventExtensions(t);return true;}});assert.throws(TypeError,function(){Reflect.setPrototypeOf(p,null);});assert.sameValue(Object.getPrototypeOf(a),null);" = false := by kernel_rfl
example : accepts "var hit=0;var inner=new Proxy({},{isExtensible:function(t){hit+=1;throw new Test262Error();}});var outer=new Proxy(inner,{setPrototypeOf:function(t,v){return true;}});assert.throws(Test262Error,function(){Reflect.setPrototypeOf(outer,null);});assert.sameValue(hit,0);" = false := by kernel_rfl
example : accepts "var hit=0;var inner=new Proxy({},{isExtensible:function(t){hit+=1;throw new Test262Error();}});var outer=new Proxy(inner,{setPrototypeOf:function(t,v){return false;}});assert.sameValue(Reflect.setPrototypeOf(outer,null),false);assert.sameValue(hit,1);" = false := by kernel_rfl
example : accepts "var x={};var p=new Proxy(x,{setPrototypeOf:null});var y=Object.create(x);assert.sameValue(Reflect.setPrototypeOf(p,y),true);assert.throws(TypeError,function(){Object.setPrototypeOf(p,y);});" = false := by kernel_rfl
example : accepts "function Y(){}var a={};var p=new Proxy(a,{});var q=new Proxy(p,{});assert(q instanceof Y);" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{getPrototypeOf(){return false;}});assert.throws(Test262Error,()=>{Object.getPrototypeOf(p);});" = false := by kernel_rfl
example : accepts "var a=[];var p=new Proxy(a,{getPrototypeOf:null});var q=new Proxy(p,{getPrototypeOf:undefined});assert.sameValue(Object.getPrototypeOf(q),Number.prototype);" = false := by kernel_rfl
example : accepts "var t={};var p=new Proxy(t,{setPrototypeOf(){return 0;}});assert.sameValue(Reflect.setPrototypeOf(p,null),true);assert.throws(TypeError,()=>{Object.setPrototypeOf(p,null)});" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var p=new Proxy({},{getPrototypeOf(){return false;}});assert.throws(TypeError,()\n=>{Object.getPrototypeOf(p);});" = false := by kernel_rfl
example : accepts "var hit=0;var inner=new Proxy({},{isExtensible:function(t){hit+=1;throw\nnew Test262Error();}});var outer=new Proxy(inner,{setPrototypeOf:function(t,v){return true;}});assert.throws(Test262Error,function(){Reflect.setPrototypeOf(outer,null);});assert.sameValue(hit,1);" = false := by kernel_rfl
example : accepts "var r=/(?:)/gfoo;var p=new Proxy(r,{});assert(Object.isExtensible(p));" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var p=new Proxy({},{getPrototypeOf(){return/*\n*/false;}});assert.throws(TypeError,()=>{Object.getPrototypeOf(p);});" = false := by kernel_rfl
example : accepts "var Reflect;var p=new Proxy({},{getPrototypeOf(){return false;}});assert.throws(TypeError,()=>{Object.getPrototypeOf(p);});" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{getPrototypeOf(Object){return false;}});assert.throws(TypeError,()=>{Object.getPrototypeOf(p);});" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{getPrototypeOf(x,x){return false;}});assert.throws(TypeError,()=>{Object.getPrototypeOf(p);});" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{setPrototypeOf:null,setPrototypeOf:undefined});assert(Object.isExtensible(p));" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{getPrototypeOf(){return p;}});function C(){}assert(p instanceof C);" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{});assert(Object.isExtensible(p));p.x=7;" = false := by kernel_rfl
example : accepts "var r=/a/g;var p=new Proxy(r,{});assert(Object.isExtensible(p));" = false := by kernel_rfl
example : accepts "assert.sameValue(1,1);" = false := by kernel_rfl

end Tests
end JsProof.Test262.ProxyPrototype
