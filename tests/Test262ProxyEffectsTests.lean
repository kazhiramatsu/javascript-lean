import Test262ProxyEffectsFacts
import Test262Reflexivity

/-!
Source regressions on synthetic Scripts. The ordinary observer always checks the original modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProxyEffects.lexAll
#print axioms JsProof.Test262.ProxyEffects.parse
#print axioms JsProof.Test262.ProxyEffects.Read.plan
#print axioms JsProof.Test262.ProxyEffects.Read.trap
#print axioms JsProof.Test262.ProxyEffects.Read.dataTarget
#print axioms JsProof.Test262.ProxyEffects.Read.dataChange
#print axioms JsProof.Test262.ProxyEffects.Read.expression
#print axioms JsProof.Test262.ProxyEffects.Reply.evaluate
#print axioms JsProof.Test262.ProxyEffects.Before.run
#print axioms JsProof.Test262.ProxyEffects.call
#print axioms JsProof.Test262.ProxyEffects.update
#print axioms JsProof.Test262.ProxyEffects.edit
#print axioms JsProof.Test262.ProxyEffects.Called
#print axioms JsProof.Test262.ProxyEffects.validate
#print axioms JsProof.Test262.ProxyEffects.invoke
#print axioms JsProof.Test262.ProxyEffects.Invokes
#print axioms JsProof.Test262.ProxyEffects.observe
#print axioms JsProof.Test262.ProxyEffects.Observed
#print axioms JsProof.Test262.ProxyEffects.evaluate
#print axioms JsProof.Test262.ProxyEffects.Evaluates
#print axioms JsProof.Test262.ProxyEffects.Step
#print axioms JsProof.Test262.ProxyEffects.Ran
#print axioms JsProof.Test262.ProxyEffects.Program.run
#print axioms JsProof.Test262.ProxyEffects.Program.verified
#print axioms JsProof.Test262.ProxyEffects.check
#print axioms JsProof.Test262.ProxyEffects.Pass
#print axioms JsProof.Test262.ProxyEffects.call_iff
#print axioms JsProof.Test262.ProxyEffects.invoke_iff
#print axioms JsProof.Test262.ProxyEffects.evaluate_iff
#print axioms JsProof.Test262.ProxyEffects.observe_iff
#print axioms JsProof.Test262.ProxyEffects.step_iff
#print axioms JsProof.Test262.ProxyEffects.execute_iff
#print axioms JsProof.Test262.ProxyEffects.Ran.unique
#print axioms JsProof.Test262.ProxyEffects.Step.count
#print axioms JsProof.Test262.ProxyEffects.Ran.count
#print axioms JsProof.Test262.ProxyEffects.verified_iff
#print axioms JsProof.Test262.ProxyEffects.check_iff
#print axioms JsProof.Test262.ProxyEffects.pass
#print axioms JsProof.Test262.ProxyEffects.duplicate_type_error
#print axioms JsProof.Test262.ProxyEffects.non_key_error
#print axioms JsProof.Test262.ProxyEffects.accepted_keys
#print axioms JsProof.Test262.ProxyEffects.closed_names
#print axioms JsProof.Test262.ProxyEffects.fixed_member
#print axioms JsProof.Test262.ProxyEffects.hidden_symbol
#print axioms JsProof.Test262.ProxyEffects.unfiltered_order
#print axioms JsProof.Test262.ProxyEffects.missing_enumerable
#print axioms JsProof.Test262.ProxyEffects.omitted_vs_undefined
#print axioms JsProof.Test262.ProxyEffects.no_setter
#print axioms JsProof.Test262.ProxyEffects.room_check
#print axioms JsProof.Test262.ProxyEffects.saw_prevention
#print axioms JsProof.Test262.ProxyEffects.fired
#print axioms JsProof.Test262.ProxyEffects.existing_key
#print axioms JsProof.Test262.ProxyEffects.missing_key
#print axioms JsProof.Test262.ProxyEffects.track_now
#print axioms JsProof.Test262.ProxyEffects.delete_sequence
#print axioms JsProof.Test262.ProxyEffects.dispatch_preserves
#print axioms JsProof.Test262.ProxyEffects.installed_own
#print axioms JsProof.Test262.ProxyEffects.creates_writable
#print axioms JsProof.Test262.ProxyEffects.definition_rejected
#print axioms JsProof.Test262.ProxyEffects.descriptor_rejected
#print axioms JsProof.Test262.ProxyEffects.retained_count
#print axioms JsProof.Test262.ProxyEffects.false_reflect_delete
#print axioms JsProof.Test262.ProxyEffects.false_strict_delete
#print axioms JsProof.Test262.ProxyEffects.false_sloppy_delete
#print axioms JsProof.Test262.ProxyEffects.false_reflect_set
#print axioms JsProof.Test262.ProxyEffects.false_strict_set
#print axioms JsProof.Test262.ProxyEffects.false_sloppy_set
#print axioms JsProof.Test262.ProxyEffects.same_observation

namespace Tests

def accepts (required : Modes) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (check required)

-- Both required variants succeed.
example : accepts .both "var p=new Proxy({x:1},{ownKeys:function(){return ['x','y'];}});var ks=Object.getOwnPropertyNames(p);assert.sameValue(ks[1],'y');assert.sameValue(ks.length,2);" = true := by kernel_rfl
example : accepts .both "var n=0;var p=new Proxy({x:1},{deleteProperty:function(t,k){Object.preventExtensions(t);n++;return true;}});assert.throws(TypeError,function(){Reflect.deleteProperty(p,'x');});assert.sameValue(n,1);assert(Reflect.deleteProperty(p,'y'));assert.sameValue(n,2);" = true := by kernel_rfl
example : accepts .both "var n=0;var p=new Proxy({},{defineProperty:function(t,k,d){Object.defineProperty(t,k,{writable:true,configurable:false});n++;return true;}});assert.throws(TypeError,function(){Reflect.defineProperty(p,'x',{writable:false});});assert.sameValue(n,1);" = true := by kernel_rfl
example : accepts .both "var s=Symbol();var p=new Proxy({},{ownKeys:function(){return [s,s];}});assert.throws(TypeError,function(){Object.keys(p);});" = true := by kernel_rfl
example : accepts .both "var t={};var p=new Proxy(t,{get:function(){return 9;}});Object.defineProperty(t,'x',{get:undefined});assert.throws(TypeError,function(){p.x;});" = true := by kernel_rfl
example : accepts .both "var t={};Object.defineProperty(t,'x',{value:0,writable:true});var p=new Proxy(t,{getOwnPropertyDescriptor:function(a,b){return Object.getOwnPropertyDescriptor(a,b);}});var d=Object.getOwnPropertyDescriptor(p,'x');Object.defineProperty(t,'x',{value:2});assert.sameValue(d.value,0);" = true := by kernel_rfl
example : accepts .both "var t={};var p=new Proxy(t,{set:function(){return '';}});assert.sameValue(Reflect.set(p,'x','v'),false);" = true := by kernel_rfl
example : accepts .both "var p=new Proxy({x:1},{ownKeys:function(){return ['x','y'];}});var ks=Object.keys(p);assert.sameValue(ks[1],undefined);assert.sameValue(ks.length,1);" = true := by kernel_rfl
example : accepts .both "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.sameValue(Reflect.deleteProperty(p,'x'),false);" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts .both "var p=new Proxy({x:1},{ownKeys:function(){return ['x','y'];}});var ks=Object.getOwnPropertyNames(p);assert.sameValue(ks[1],'y');assert.sameValue(ks.length,1);" = false := by kernel_rfl
example : accepts .both "var n=0;var p=new Proxy({x:1},{deleteProperty:function(t,k){Object.preventExtensions(t);n++;return true;}});assert.throws(TypeError,function(){Reflect.deleteProperty(p,'x');});assert.sameValue(n,1);assert(Reflect.deleteProperty(p,'y'));assert.sameValue(n,1);" = false := by kernel_rfl
example : accepts .both "var n=0;var p=new Proxy({},{defineProperty:function(t,k,d){Object.defineProperty(t,k,{writable:true,configurable:false});n++;return true;}});assert.throws(TypeError,function(){Reflect.defineProperty(p,'x',{writable:false});});assert.sameValue(n,0);" = false := by kernel_rfl
example : accepts .both "var s=Symbol();var p=new Proxy({},{ownKeys:function(){return [s,Symbol()];}});assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl
example : accepts .both "var t={};var p=new Proxy(t,{get:function(){return 9;}});Object.defineProperty(t,'x',{get:undefined,configurable:true});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepts .both "var t={};Object.defineProperty(t,'x',{value:0,writable:true});var p=new Proxy(t,{getOwnPropertyDescriptor:function(a,b){return Object.getOwnPropertyDescriptor(a,b);}});var d=Object.getOwnPropertyDescriptor(p,'x');Object.defineProperty(t,'x',{value:2});assert.sameValue(d.value,2);" = false := by kernel_rfl
example : accepts .both "var t={};var p=new Proxy(t,{set:function(){return '';}});assert.sameValue(Reflect.set(p,'x','v'),true);" = false := by kernel_rfl
example : accepts .both "var p=new Proxy({x:1},{ownKeys:function(){return ['x','y'];}});var ks=Object.keys(p);assert.sameValue(ks[1],'y');assert.sameValue(ks.length,2);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts .both "var t={};var p=new Proxy(t,{set:function(){return '';}});assert.sameValue(Reflect.set(p,'x','v'),false);@" = false := by kernel_rfl
example : accepts .both "var n=0;var p=new Proxy({x:1},{deleteProperty:function(t,k){Object.preventExtensions(t);n/*\n*/++;return true;}});assert.throws(TypeError,function(){Reflect.deleteProperty(p,'x');});assert.sameValue(n,1);assert(Reflect.deleteProperty(p,'y'));assert.sameValue(n,2);" = false := by kernel_rfl
example : accepts .both "var t={};var p=new Proxy(t,{get:function(){return 9;}});Object.defineProperty(t,'x',{get:undefined});assert.throws(TypeError,function(){p.x=;});" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts .both "var n=0;var p=new Proxy({},{defineProperty:function(t,k,n){Object.defineProperty(t,k,{writable:true,configurable:false});n++;return true;}});assert.throws(TypeError,function(){Reflect.defineProperty(p,'x',{writable:false});});assert.sameValue(n,1);" = false := by kernel_rfl
example : accepts .both "var p=new Proxy({x:1},{ownKeys:function(){return/*\n*/['x','y'];}});var ks=Object.getOwnPropertyNames(p);assert.sameValue(ks[1],'y');assert.sameValue(ks.length,2);" = false := by kernel_rfl
example : accepts .both "var t={};var p=new Proxy(t,{get:function(){return 9;}});Object.defineProperty(t,'x',{get:undefined,value:0});assert.throws(TypeError,function(){p.x;});" = false := by kernel_rfl
example : accepts .both "var Object={};var p=new Proxy(t,{set:function(){return '';}});assert.sameValue(Reflect.set(p,'x','v'),false);" = false := by kernel_rfl
example : accepts .both "var t={};Object.defineProperty(t,'x',{value:0,writable:true});var p=new Proxy(t,{getOwnPropertyDescriptor:function(a,b){return Object.getOwnPropertyDescriptor(a,b);}});var t=Object.getOwnPropertyDescriptor(p,'x');Object.defineProperty(t,'x',{value:2});assert.sameValue(d.value,0);" = false := by kernel_rfl
example : accepts .both "var n=0;var p=new Proxy({x:1},{deleteProperty:function(t,k){Object.preventExtensions(t);n++;return true;}});assert.throws(TypeError,function(){Reflect.deleteProperty(p,'x');});assert.sameValue(n,1);assert(Reflect.deleteProperty(p,'y'));assert.sameValue(n,2);side();" = false := by kernel_rfl
example : accepts .both "var s=Symbol();var p=new Proxy({},{ownKeys:function(){return [...s,s];}});assert.throws(TypeError,function(){Object.keys(p);});" = false := by kernel_rfl

-- Fresh accessor and symbol identities cannot be collapsed.
example : accepts .both "var t={};Object.defineProperty(t,'x',{get:function(){return 1;}});var p=new Proxy(t,{getOwnPropertyDescriptor:function(a,k){var q={};Object.defineProperty(q,'x',{get:function(){return 1;}});return Object.getOwnPropertyDescriptor(q,k);}});var d=Object.getOwnPropertyDescriptor(p,'x');assert.sameValue(d.configurable,false);" = false := by kernel_rfl
example : accepts .both "var t={x:Symbol()};Object.defineProperty(t,'x',{configurable:false,writable:false});var p=new Proxy(t,{getOwnPropertyDescriptor:function(a,k){var q={x:Symbol()};Object.defineProperty(q,'x',{configurable:false,writable:false});return Object.getOwnPropertyDescriptor(q,k);}});var d=Object.getOwnPropertyDescriptor(p,'x');assert.sameValue(d.configurable,false);" = false := by kernel_rfl

-- Only the sloppy Script succeeds.
example : accepts .sloppy "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.sameValue(delete p.x,false);" = true := by kernel_rfl
example : accepts .strict "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.sameValue(delete p.x,false);" = false := by kernel_rfl
example : accepts .both "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.sameValue(delete p.x,false);" = false := by kernel_rfl
example : accepts .sloppy "var p=new Proxy({},{set:function(){return 0;}});assert.sameValue(p.x=5,5);" = true := by kernel_rfl
example : accepts .strict "var p=new Proxy({},{set:function(){return 0;}});assert.sameValue(p.x=5,5);" = false := by kernel_rfl
example : accepts .both "var p=new Proxy({},{set:function(){return 0;}});assert.sameValue(p.x=5,5);" = false := by kernel_rfl

-- Only the strict Script succeeds.
example : accepts .strict "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.throws(TypeError,function(){delete p.x;});" = true := by kernel_rfl
example : accepts .sloppy "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.throws(TypeError,function(){delete p.x;});" = false := by kernel_rfl
example : accepts .both "var p=new Proxy({},{deleteProperty:function(){return false;}});assert.throws(TypeError,function(){delete p.x;});" = false := by kernel_rfl
example : accepts .strict "var p=new Proxy({},{set:function(){return 0;}});assert.throws(TypeError,function(){p.x=5;});" = true := by kernel_rfl
example : accepts .sloppy "var p=new Proxy({},{set:function(){return 0;}});assert.throws(TypeError,function(){p.x=5;});" = false := by kernel_rfl
example : accepts .both "var p=new Proxy({},{set:function(){return 0;}});assert.throws(TypeError,function(){p.x=5;});" = false := by kernel_rfl

end Tests
end JsProof.Test262.ProxyEffects
