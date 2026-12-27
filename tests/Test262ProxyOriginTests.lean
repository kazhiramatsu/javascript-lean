import Test262ProxyOriginFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProxyOrigin.lexAll
#print axioms JsProof.Test262.ProxyOrigin.parse
#print axioms JsProof.Test262.ProxyOrigin.Read.plan
#print axioms JsProof.Test262.ProxyOrigin.Read.decoded
#print axioms JsProof.Test262.ProxyOrigin.Read.fields
#print axioms JsProof.Test262.ProxyOrigin.Read.body
#print axioms JsProof.Test262.ProxyOrigin.Read.request
#print axioms JsProof.Test262.ProxyOrigin.Plan.start
#print axioms JsProof.Test262.ProxyOrigin.editTarget
#print axioms JsProof.Test262.ProxyOrigin.resolve
#print axioms JsProof.Test262.ProxyOrigin.dispatch
#print axioms JsProof.Test262.ProxyOrigin.call
#print axioms JsProof.Test262.ProxyOrigin.rejectPrimitive
#print axioms JsProof.Test262.ProxyOrigin.invoke
#print axioms JsProof.Test262.ProxyOrigin.Invokes
#print axioms JsProof.Test262.ProxyOrigin.Resolves
#print axioms JsProof.Test262.ProxyOrigin.Effect.commit
#print axioms JsProof.Test262.ProxyOrigin.Results
#print axioms JsProof.Test262.ProxyOrigin.Step
#print axioms JsProof.Test262.ProxyOrigin.Ran
#print axioms JsProof.Test262.ProxyOrigin.Program.run
#print axioms JsProof.Test262.ProxyOrigin.Program.check
#print axioms JsProof.Test262.ProxyOrigin.Pass
#print axioms JsProof.Test262.ProxyOrigin.resolve_iff
#print axioms JsProof.Test262.ProxyOrigin.finish_iff
#print axioms JsProof.Test262.ProxyOrigin.invoke_iff
#print axioms JsProof.Test262.ProxyOrigin.step_iff
#print axioms JsProof.Test262.ProxyOrigin.execute_iff
#print axioms JsProof.Test262.ProxyOrigin.Ran.unique
#print axioms JsProof.Test262.ProxyOrigin.Step.count
#print axioms JsProof.Test262.ProxyOrigin.Ran.count
#print axioms JsProof.Test262.ProxyOrigin.check_iff
#print axioms JsProof.Test262.ProxyOrigin.pass
#print axioms JsProof.Test262.ProxyOrigin.Invokes.unique
#print axioms JsProof.Test262.ProxyOrigin.revoked_first
#print axioms JsProof.Test262.ProxyOrigin.not_callable
#print axioms JsProof.Test262.ProxyOrigin.selected
#print axioms JsProof.Test262.ProxyOrigin.callback_escapes
#print axioms JsProof.Test262.ProxyOrigin.primitive_construct
#print axioms JsProof.Test262.ProxyOrigin.arguments_apply
#print axioms JsProof.Test262.ProxyOrigin.arguments_construct
#print axioms JsProof.Test262.ProxyOrigin.builtin_error_current
#print axioms JsProof.Test262.ProxyOrigin.callback_origin
#print axioms JsProof.Test262.ProxyOrigin.array_origin
#print axioms JsProof.Test262.ProxyOrigin.descriptor_origin
#print axioms JsProof.Test262.ProxyOrigin.read_frozen
#print axioms JsProof.Test262.ProxyOrigin.edit_visible
#print axioms JsProof.Test262.ProxyOrigin.closed_visible
#print axioms JsProof.Test262.ProxyOrigin.assignment_route
#print axioms JsProof.Test262.ProxyOrigin.refusal_after_capture
#print axioms JsProof.Test262.ProxyOrigin.capture_preserved
#print axioms JsProof.Test262.ProxyOrigin.capture_on_success
#print axioms JsProof.Test262.ProxyOrigin.commit_stable
#print axioms JsProof.Test262.ProxyOrigin.Step.revoked
#print axioms JsProof.Test262.ProxyOrigin.Ran.revoked
#print axioms JsProof.Test262.ProxyOrigin.success_hosts

namespace Tests

def accepted (n : Nat) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check n)

-- Successful definitions and assertions.
example : accepted 0 "var slot;var t={};var p=new Proxy(t,{defineProperty:function(a,k,d){slot=d;return slot;}});p.x=42;assert.sameValue(Object.getPrototypeOf(slot),Object.prototype);" = true := by kernel_rfl
example : accepted 0 "var slot;var t={};var p=new Proxy(t,{defineProperty:function(a,k,d){slot=d;return slot;}});Object.preventExtensions(t);assert.throws(TypeError,function(){p.x=0;});assert.sameValue(Object.getPrototypeOf(slot),Object.prototype);" = true := by kernel_rfl
example : accepted 1 "var C=$262.createRealm().global.eval('new Proxy(function(){},{construct:function(a,args){return args;}})');assert.sameValue(new C().constructor,Array);" = true := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get: {}});assert.throws(TypeError,function(){p.x;});" = true := by kernel_rfl
example : accepted 0 "var r=Proxy.revocable({}, {get:function(){throw new Test262Error();}});r.revoke();assert.throws(TypeError,function(){r.proxy.x;});" = true := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{get:function(){return -0;}});Object.defineProperty(t,'x',{value:0});assert.throws(TypeError,function(){p.x;});" = true := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{get:function(){return NaN;}});Object.defineProperty(t,'x',{value:-0});assert.throws(TypeError,function(){p.x;});" = true := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){p.z;});" = true := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{defineProperty:function(){return true;}});Object.preventExtensions(t);assert.throws(TypeError,function(){p.x=0;});" = true := by kernel_rfl
example : accepted 0 "var C=new Proxy(function(){throw new Test262Error();},{construct:function(){return 5;}});assert.throws(TypeError,function(){new C();});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted 0 "var p=new Proxy({}, {has: {}});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get: {}});assert.throws(Test262Error,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var r=Proxy.revocable({}, {get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){r.proxy.x;});" = false := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{get:function(){return NaN;}});Object.defineProperty(t,'x',{value:NaN});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{get:function(){return -0;}});Object.defineProperty(t,'x',{value:-0});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{get:function(){return 0;}});Object.defineProperty(t,'x',{configurable:true,value:-0});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){p.z;});" = false := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{defineProperty:function(){return true;}});assert.throws(TypeError,function(){p.x=0;});" = false := by kernel_rfl
example : accepted 1 "var C=$262.createRealm().global.eval('new Proxy(function(){},{construct:function(a,args){return a;}})');assert.sameValue(new C().constructor,Array);" = false := by kernel_rfl
example : accepted 0 "var C=new Proxy(function(){throw new Test262Error();},{construct:function(){return {};}});assert.throws(TypeError,function(){new C();});" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted 0 "var p=new Proxy({}, {get: {}});assert.throws(TypeError,function(){p.x;});@" = false := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get: {}});assert.throws(TypeError,function(){p.x=;});" = false := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get:function(){throw/*\n*/new Test262Error();}});assert.throws(Test262Error,function(){p.z;});" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted 0 "var Object=new Proxy({}, {get: {}});assert.throws(TypeError,function(){Object.x;});" = false := by kernel_rfl
example : accepted 1 "var C=$262.createRealm().global.eval('new Proxy(function(){},{construct:function(a,args){return/*\\n*/args;}})');assert.sameValue(new C().constructor,Array);" = false := by kernel_rfl
example : accepted 1 "var C=$262.createRealm().global.eval('new Proxy(function(){},{construct:function(a,args){return args;}});false');assert.sameValue(new C().constructor,Array);" = false := by kernel_rfl
example : accepted 1 "var C=$262.createRealm().global.eval('new Proxy(function(){},{construct:function(args,args){return args;}})');assert.sameValue(new C().constructor,Array);" = false := by kernel_rfl
example : accepted 0 "var slot;var t={};var p=new Proxy(t,{defineProperty:function(slot,k,d){slot=d;return slot;}});p.x=0;assert.sameValue(Object.getPrototypeOf(slot),Object.prototype);" = false := by kernel_rfl
example : accepted 0 "var t={};var p=new Proxy(t,{defineProperty:function(){return true;}});Object.preventExtensions(t);assert.throws(TypeError,function(){p.__proto__=0;});" = false := by kernel_rfl
example : accepted 0 "var p;var p=new Proxy({}, {get: {}});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get: {}});assert.throws(TypeError,function(){p.x;});unknown();" = false := by kernel_rfl
example : accepted 0 "var C=new Proxy(function(){throw new Test262Error();},{construct:function(){return/*\n*/5;}});assert.throws(TypeError,function(){new C();});" = false := by kernel_rfl
example : accepted 0 "var p=new Proxy({}, {get: {},get:{}});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl

example : accepted 1 "var p=new Proxy({},{get:{}});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepted 0 "var c=$262.createRealm().global.Proxy;var p=new c({},{get:{}});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
end Tests
end JsProof.Test262.ProxyOrigin
