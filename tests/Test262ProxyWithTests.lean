import Test262ProxyWithFacts
import Test262Reflexivity

/-!
Source-bound synthetic checks and trust audit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProxyWith.lexAll
#print axioms JsProof.Test262.ProxyWith.parse
#print axioms JsProof.Test262.ProxyWith.scan
#print axioms JsProof.Test262.ProxyWith.Read.custom
#print axioms JsProof.Test262.ProxyWith.Read.getter
#print axioms JsProof.Test262.ProxyWith.Read.statement
#print axioms JsProof.Test262.ProxyWith.Read.block
#print axioms JsProof.Test262.ProxyWith.Read.command
#print axioms JsProof.Test262.ProxyWith.Read.declaration
#print axioms JsProof.Test262.ProxyWith.World.lexicalClear
#print axioms JsProof.Test262.ProxyWith.World.constantClear
#print axioms JsProof.Test262.ProxyWith.World.literal
#print axioms JsProof.Test262.ProxyWith.World.wrap
#print axioms JsProof.Test262.ProxyWith.World.register
#print axioms JsProof.Test262.ProxyWith.World.raw
#print axioms JsProof.Test262.ProxyWith.World.initial
#print axioms JsProof.Test262.ProxyWith.World.declare
#print axioms JsProof.Test262.ProxyWith.World.define
#print axioms JsProof.Test262.ProxyWith.World.install
#print axioms JsProof.Test262.ProxyWith.World.remove
#print axioms JsProof.Test262.ProxyWith.World.changeMask
#print axioms JsProof.Test262.ProxyWith.property
#print axioms JsProof.Test262.ProxyWith.readProperty
#print axioms JsProof.Test262.ProxyWith.getter
#print axioms JsProof.Test262.ProxyWith.notify
#print axioms JsProof.Test262.ProxyWith.hasProperty
#print axioms JsProof.Test262.ProxyWith.get
#print axioms JsProof.Test262.ProxyWith.set
#print axioms JsProof.Test262.ProxyWith.checkMask
#print axioms JsProof.Test262.ProxyWith.hasBinding
#print axioms JsProof.Test262.ProxyWith.resolve
#print axioms JsProof.Test262.ProxyWith.readBinding
#print axioms JsProof.Test262.ProxyWith.writeBinding
#print axioms JsProof.Test262.ProxyWith.RefRead
#print axioms JsProof.Test262.ProxyWith.RefWrite
#print axioms JsProof.Test262.ProxyWith.operation
#print axioms JsProof.Test262.ProxyWith.statement
#print axioms JsProof.Test262.ProxyWith.command
#print axioms JsProof.Test262.ProxyWith.verify
#print axioms JsProof.Test262.ProxyWith.compareLog
#print axioms JsProof.Test262.ProxyWith.Step
#print axioms JsProof.Test262.ProxyWith.Ran
#print axioms JsProof.Test262.ProxyWith.Program.run
#print axioms JsProof.Test262.ProxyWith.Program.check
#print axioms JsProof.Test262.ProxyWith.Pass
#print axioms JsProof.Test262.ProxyWith.Selected
#print axioms JsProof.Test262.ProxyWith.chain_normal
#print axioms JsProof.Test262.ProxyWith.chain_abrupt
#print axioms JsProof.Test262.ProxyWith.chain_unsupported
#print axioms JsProof.Test262.ProxyWith.catches_iff
#print axioms JsProof.Test262.ProxyWith.execute_iff
#print axioms JsProof.Test262.ProxyWith.Ran.unique
#print axioms JsProof.Test262.ProxyWith.caught_site
#print axioms JsProof.Test262.ProxyWith.check_iff
#print axioms JsProof.Test262.ProxyWith.pass
#print axioms JsProof.Test262.ProxyWith.no_strict
#print axioms JsProof.Test262.ProxyWith.selected_iff
#print axioms JsProof.Test262.ProxyWith.bound
#print axioms JsProof.Test262.ProxyWith.pass_outer
#print axioms JsProof.Test262.ProxyWith.no_unscopables
#print axioms JsProof.Test262.ProxyWith.has_abrupt
#print axioms JsProof.Test262.ProxyWith.selected_then_read
#print axioms JsProof.Test262.ProxyWith.found_again
#print axioms JsProof.Test262.ProxyWith.disappeared_read
#print axioms JsProof.Test262.ProxyWith.disappeared_write
#print axioms JsProof.Test262.ProxyWith.exists_write
#print axioms JsProof.Test262.ProxyWith.read_rechecks
#print axioms JsProof.Test262.ProxyWith.strict_delete
#print axioms JsProof.Test262.ProxyWith.update_keeps_reference
#print axioms JsProof.Test262.ProxyWith.update_read_fault
#print axioms JsProof.Test262.ProxyWith.unmodelled_not_caught
#print axioms JsProof.Test262.ProxyWith.revoked_first
#print axioms JsProof.Test262.ProxyWith.has_dead
#print axioms JsProof.Test262.ProxyWith.has_fault
#print axioms JsProof.Test262.ProxyWith.has_true
#print axioms JsProof.Test262.ProxyWith.has_false
#print axioms JsProof.Test262.ProxyWith.cannot_hide
#print axioms JsProof.Test262.ProxyWith.mask_failure
#print axioms JsProof.Test262.ProxyWith.mask_result
#print axioms JsProof.Test262.ProxyWith.blocked_outer
#print axioms JsProof.Test262.ProxyWith.getter_abrupt
#print axioms JsProof.Test262.ProxyWith.getter_remove

namespace Tests

def accepts (body : String) (helper : Helpers := .plain) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helper)

-- Executable observations in sloppy Scripts.
example : accepts "var x=3;var env={x:2};env[Symbol.unscopables]={x:true};with(env){assert.sameValue(x,3);}" = true := by kernel_rfl
example : accepts "var env={x:2};env[Symbol.unscopables]={x:0};with(env){x+=3;}assert.sameValue(env.x,5);" = true := by kernel_rfl
example : accepts "var env={x:1};var p=new Proxy(env,{});with(p){x++;}assert.sameValue(env.x,2);" = true := by kernel_rfl
example : accepts "var e=Proxy.revocable({},{});e.revoke();assert.throws(TypeError,function(){with(e.proxy){x;}});" = true := by kernel_rfl
example : accepts "var t={};Object.defineProperty(t,'x',{value:0});var e=new Proxy(t,{has:function(){return false;}});assert.throws(TypeError,function(){with(e){x;}});" = true := by kernel_rfl
example : accepts "var t={x:0};Object.preventExtensions(t);var e=new Proxy(t,{has:function(){return false;}});assert.throws(TypeError,function(){with(e){x;}});" = true := by kernel_rfl
example : accepts "var x=4;var reads=0;var t={};Object.defineProperty(t,Symbol.unscopables,{get:function(){reads++;}});with(t){x;}assert.sameValue(reads,0);" = true := by kernel_rfl
example : accepts "var count=0;var env={x:1,get [Symbol.unscopables](){count++;delete env.x;return null;}};var result=null;with(env){result=x;}assert.sameValue(result,undefined);assert.sameValue(count,1);" = true := by kernel_rfl
example : accepts "var count=0;var env={x:1,get [Symbol.unscopables](){count++;delete env.x;return null;}};with(env){x=3;}assert.sameValue(env.x,3);assert.sameValue(count,1);" = true := by kernel_rfl
example : accepts "var t={x:1};t[Symbol.unscopables]={};Object.defineProperty(t[Symbol.unscopables],'x',{get:function(){throw new Test262Error();}});with(t){assert.throws(Test262Error,function(){x;});}" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var x=0;var t={x:1};t[Symbol.unscopables]={x:true};with(t){assert.sameValue(x,1);}" = false := by kernel_rfl
example : accepts "var t={x:1};with(t){x--;}assert.sameValue(t.x,-0);" = false := by kernel_rfl
example : accepts "var t={x:1};var p=new Proxy(t,{});with(p){x=8;}assert.sameValue(t.x,1);" = false := by kernel_rfl
example : accepts "var t={};var p=new Proxy(t,{has:function(){throw new Test262Error();}});assert.throws(TypeError,function(){with(p){x;}});" = false := by kernel_rfl
example : accepts "var t={x:1};assert.throws(TypeError,function(){with(t){x;}});" = false := by kernel_rfl
example : accepts "var t={x:1};with(t){assert.sameValue(x,2);}assert.sameValue(1,1);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var t={x:0};with(t){x\n++;}assert.sameValue(t.x,1);" = false := by kernel_rfl
example : accepts "var t={x:0};with(t){x/*\n*/--;}assert.sameValue(t.x,-1);" = false := by kernel_rfl
example : accepts "var t={};var p=new Proxy(t,{has:function(){throw\nnew Test262Error();}});assert.throws(Test262Error,function(){with(p){x;}});" = false := by kernel_rfl
example : accepts "'use strict';var t={x:1};with(t){assert.sameValue(x,1);}" = false := by kernel_rfl
example : accepts "var t={x:1};with(t){assert.sameValue(x,1);" = false := by kernel_rfl

-- Conservative exclusions, shadowing and helper mismatches.
example : accepts "var e={};with(e){x;}" = false := by kernel_rfl
example : accepts "var e={x:1};with(e){x;}" = false := by kernel_rfl
example : accepts "var e={x:1};assert.sameValue(e.x,1);" = false := by kernel_rfl
example : accepts "var e={x:1};with(e){assert.sameValue(x,1);}void 0;" = false := by kernel_rfl
example : accepts "var assert={};var e={x:1};with(e){assert.sameValue(x,1);}" = false := by kernel_rfl
example : accepts "var e={};Object.defineProperty(e,'undefined',{value:1});var z;with(e){assert.sameValue(z,undefined);}" = false := by kernel_rfl
example : accepts "var e={};Object.defineProperty(e,'Infinity',{value:1});var z=-Infinity;with(e){assert.sameValue(z,-Infinity);}" = false := by kernel_rfl
example : accepts "var e={};Object.defineProperty(e,'NaN',{value:1});var z=NaN;with(e){assert.sameValue(z,NaN);}" = false := by kernel_rfl
example : accepts "var a={};Object.defineProperty(a,'Symbol',{value:null});var b;var z=0;with(a){with(b={x:1,get [Symbol.unscopables](){z++;}}){x;}}assert.sameValue(z,1);" = false := by kernel_rfl
example : accepts "var count=0;var env={x:1,get [Symbol.unscopables](){count++;delete env.x;return null;}};with(env){assert.throws(ReferenceError,function(){'use\\x20strict';x;});}" = false := by kernel_rfl
example : accepts "var p=new Proxy({},{has:function(){return\ntrue;}});with(p){x;}assert.sameValue(0,0);" = false := by kernel_rfl
example : accepts "var t={x:1};with(t){x;}verifyProperty(t,'x',{value:1,writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
example : accepts "var t={x:1};var p=new Proxy(t,allowProxyTraps({}));assert.throws(Test262Error,function(){with(p){x;}});" = false := by kernel_rfl
example : accepts "var t={x:1};with(t){x;}var a=[];assert.compareArray(a,[]);" = false := by kernel_rfl

-- Strict nested functions recheck missing bindings. The pinned V8 disagrees.
example : accepts "var count=0;var env={x:1,get [Symbol.unscopables](){count++;delete env.x;return null;}};var result=null;with(env){assert.throws(ReferenceError,function(){'use strict';result=x;});}assert.sameValue(count,1);assert.sameValue(result,null);" = true := by kernel_rfl
example : accepts "var count=0;var env={x:1,get [Symbol.unscopables](){count++;delete env.x;return null;}};with(env){assert.throws(ReferenceError,function(){'use strict';x=7;});}assert.sameValue(count,1);assert.sameValue(Object.getOwnPropertyDescriptor(env,'x'),undefined);" = true := by kernel_rfl
example : accepts "var t={x:1};with(t){x;}verifyProperty(t,'x',{value:1,writable:true,enumerable:true,configurable:true});" .property = true := by kernel_rfl
example : accepts "var t={x:1};var p=new Proxy(t,allowProxyTraps({}));assert.throws(Test262Error,function(){with(p){x;}});" .logging = true := by kernel_rfl
example : accepts "var t={x:1};with(t){x;}var a=[];assert.compareArray(a,[]);" .logging = true := by kernel_rfl

end Tests
end JsProof.Test262.ProxyWith
