import Test262ProxyCreateFacts
import Test262Reflexivity

/-!
Synthetic Script regressions. The helper environment is selected independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProxyCreate.lexAll
#print axioms JsProof.Test262.ProxyCreate.parse
#print axioms JsProof.Test262.ProxyCreate.Read.name
#print axioms JsProof.Test262.ProxyCreate.Read.expr
#print axioms JsProof.Test262.ProxyCreate.Read.callback
#print axioms JsProof.Test262.ProxyCreate.Read.ordering
#print axioms JsProof.Test262.ProxyCreate.World.resolve
#print axioms JsProof.Test262.ProxyCreate.World.shape
#print axioms JsProof.Test262.ProxyCreate.make
#print axioms JsProof.Test262.ProxyCreate.Makes
#print axioms JsProof.Test262.ProxyCreate.create
#print axioms JsProof.Test262.ProxyCreate.Creates
#print axioms JsProof.Test262.ProxyCreate.clear
#print axioms JsProof.Test262.ProxyCreate.Cell.revoke
#print axioms JsProof.Test262.ProxyCreate.allocate
#print axioms JsProof.Test262.ProxyCreate.invoke
#print axioms JsProof.Test262.ProxyCreate.call
#print axioms JsProof.Test262.ProxyCreate.read
#print axioms JsProof.Test262.ProxyCreate.verify
#print axioms JsProof.Test262.ProxyCreate.World.helper
#print axioms JsProof.Test262.ProxyCreate.World.builtin
#print axioms JsProof.Test262.ProxyCreate.World.names
#print axioms JsProof.Test262.ProxyCreate.observe
#print axioms JsProof.Test262.ProxyCreate.Observed
#print axioms JsProof.Test262.ProxyCreate.evaluate
#print axioms JsProof.Test262.ProxyCreate.Step
#print axioms JsProof.Test262.ProxyCreate.Ran
#print axioms JsProof.Test262.ProxyCreate.Program.run
#print axioms JsProof.Test262.ProxyCreate.Program.check
#print axioms JsProof.Test262.ProxyCreate.Pass
#print axioms JsProof.Test262.ProxyCreate.cleared
#print axioms JsProof.Test262.ProxyCreate.clear_other
#print axioms JsProof.Test262.ProxyCreate.new_cell
#print axioms JsProof.Test262.ProxyCreate.old_cell
#print axioms JsProof.Test262.ProxyCreate.make_iff
#print axioms JsProof.Test262.ProxyCreate.create_iff
#print axioms JsProof.Test262.ProxyCreate.clear_twice
#print axioms JsProof.Test262.ProxyCreate.revoke_twice
#print axioms JsProof.Test262.ProxyCreate.shape_preserved
#print axioms JsProof.Test262.ProxyCreate.call_after_revoke
#print axioms JsProof.Test262.ProxyCreate.method_gate
#print axioms JsProof.Test262.ProxyCreate.verified
#print axioms JsProof.Test262.ProxyCreate.helper_gate
#print axioms JsProof.Test262.ProxyCreate.observe_iff
#print axioms JsProof.Test262.ProxyCreate.step_iff
#print axioms JsProof.Test262.ProxyCreate.execute_iff
#print axioms JsProof.Test262.ProxyCreate.Ran.unique
#print axioms JsProof.Test262.ProxyCreate.Step.count
#print axioms JsProof.Test262.ProxyCreate.Ran.count
#print axioms JsProof.Test262.ProxyCreate.check_iff
#print axioms JsProof.Test262.ProxyCreate.pass
#print axioms JsProof.Test262.ProxyCreate.Cell.start_linked
#print axioms JsProof.Test262.ProxyCreate.Cell.Linked.after
#print axioms JsProof.Test262.ProxyCreate.Linked.lookup
#print axioms JsProof.Test262.ProxyCreate.Linked.add
#print axioms JsProof.Test262.ProxyCreate.Linked.clear
#print axioms JsProof.Test262.ProxyCreate.allocation_preserves
#print axioms JsProof.Test262.ProxyCreate.creation_preserves
#print axioms JsProof.Test262.ProxyCreate.binding_preserves
#print axioms JsProof.Test262.ProxyCreate.declaration_preserves
#print axioms JsProof.Test262.ProxyCreate.call_preserves
#print axioms JsProof.Test262.ProxyCreate.invoke_preserves
#print axioms JsProof.Test262.ProxyCreate.read_preserves
#print axioms JsProof.Test262.ProxyCreate.evaluation_preserves
#print axioms JsProof.Test262.ProxyCreate.Step.linked
#print axioms JsProof.Test262.ProxyCreate.Ran.linked
#print axioms JsProof.Test262.ProxyCreate.wraps_proxy
#print axioms JsProof.Test262.ProxyCreate.wraps_revoked
#print axioms JsProof.Test262.ProxyCreate.any_handler
#print axioms JsProof.Test262.ProxyCreate.shape_allocated
#print axioms JsProof.Test262.ProxyCreate.old_proxy_untouched
#print axioms JsProof.Test262.ProxyCreate.still_callable
#print axioms JsProof.Test262.ProxyCreate.application
#print axioms JsProof.Test262.ProxyCreate.order_and_parent
#print axioms JsProof.Test262.ProxyCreate.revoker_fields
#print axioms JsProof.Test262.ProxyCreate.probe_deleted
#print axioms JsProof.Test262.ProxyCreate.checked_links

namespace Tests

def accepts (h : Helpers) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check h)

-- Both required variants succeed.
example : accepts .plain "var a=Proxy.revocable(function(){},{});a.revoke();assert.sameValue(typeof a.proxy,'function');assert.throws(TypeError,function(){a.proxy();});" = true := by kernel_rfl
example : accepts .plain "var a=Proxy.revocable(function(){},{});a.revoke();var q=new Proxy(a.proxy,{});assert.sameValue(typeof q,'function');assert.throws(TypeError,function(){q();});" = true := by kernel_rfl
example : accepts .plain "var a=Proxy.revocable(function(){},{});a.revoke();assert.sameValue(a.revoke(),undefined);" = true := by kernel_rfl
example : accepts .plain "assert.throws(TypeError,function(){new Proxy({},-0);});" = true := by kernel_rfl
example : accepts .plain "assert.throws(TypeError,function(){Proxy({}, {});});" = true := by kernel_rfl
example : accepts .ctor "var p=new Proxy(eval,{});p();assert.sameValue(isConstructor(p),false);assert.throws(TypeError,function(){new p();});" = true := by kernel_rfl
example : accepts .plain "var p=new Proxy(eval,{});p();assert.sameValue(isConstructor(p),false);assert.throws(TypeError,function(){new p();});" = false := by kernel_rfl
example : accepts .plain "var t={x:'a'};var p=Proxy.revocable(t,{get:function(v,k){return v[k]+'b';}});assert.sameValue(p.proxy.x,'ab');" = true := by kernel_rfl
example : accepts .property "var f=Proxy.revocable({},{}).revoke;verifyProperty(f,'name',{value:'',writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts .plain "var f=Proxy.revocable({},{}).revoke;verifyProperty(f,'name',{value:'',writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts .plain "var keys=Object.getOwnPropertyNames(Proxy);var i=keys.indexOf('length');var j=keys.indexOf('name');assert(i>=0&&j===i+1);" = true := by kernel_rfl
example : accepts .plain "assert.sameValue(typeof Proxy.revocable,'function');" = true := by kernel_rfl
example : accepts .plain "var a=Proxy.revocable({},{});var b=Proxy.revocable({x:'abc'},{get:function(t,k){return t[k]+'!';}});a.revoke();assert.sameValue(b.proxy.x,'abc!');" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts .plain "var a=Proxy.revocable(function(){},{});a.revoke();assert.sameValue(typeof a.proxy,'object');" = false := by kernel_rfl
example : accepts .plain "assert.throws(TypeError,function(){new Proxy({}, {});});" = false := by kernel_rfl
example : accepts .plain "var a=Proxy.revocable(function(){},{});a.revoke();assert.throws(TypeError,function(){a.revoke();});" = false := by kernel_rfl
example : accepts .ctor "var p=new Proxy(eval,{});p();assert.sameValue(isConstructor(p),true);assert.throws(TypeError,function(){new p();});" = false := by kernel_rfl
example : accepts .plain "var t={x:'a'};var p=Proxy.revocable(t,{get:function(v,k){return v[k]+'b';}});assert.sameValue(p.proxy.x,'ba');" = false := by kernel_rfl
example : accepts .plain "assert.sameValue(typeof Proxy.revocable,'object');" = false := by kernel_rfl
example : accepts .plain "var p=new Proxy(function(){},{});assert.throws(TypeError,function(){p();});" = false := by kernel_rfl
example : accepts .plain "var r=Proxy.revocable({},{});assert.sameValue(r.revoke(),true);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts .plain "assert.sameValue(typeof Proxy.revocable,'function');@" = false := by kernel_rfl
example : accepts .plain "assert.throws(TypeError,()/*\n*/=>{new Proxy({},{});});" = false := by kernel_rfl
example : accepts .plain "var keys=Object.getOwnPropertyNames(Proxy);var i=keys.indexOf('length');var j=keys.indexOf('name');assert(i> =0&&j===i+1);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts .plain "var t={x:'a'};var p=Proxy.revocable(t,{get:function(v,k){return/*\n*/ v[k]+'b';}});assert.sameValue(p.proxy.x,'ab');" = false := by kernel_rfl
example : accepts .plain "var keys=Object.getOwnPropertyNames(Proxy);var i=keys.indexOf('length');var j=keys.indexOf('name');assert(i>=0&&j===i+2);" = false := by kernel_rfl
example : accepts .plain "var keys=Object.getOwnPropertyNames(Proxy);var i=keys.indexOf('length');var i=keys.indexOf('name');assert(i>=0&&j===i+1);" = false := by kernel_rfl
example : accepts .plain "var keys=ProxyObject.getOwnPropertyNames(Proxy);var i=keys.indexOf('length');var j=keys.indexOf('name');assert(i>=0&&j===i+1);" = false := by kernel_rfl
example : accepts .ctor "var isConstructor=new Proxy(eval,{});p();assert.sameValue(isConstructor(p),false);assert.throws(TypeError,function(){new p();});" = false := by kernel_rfl
example : accepts .plain "var f=Proxy.revocable({},{}).revoke;assert.throws(TypeError,function(){new f(2);});" = false := by kernel_rfl
example : accepts .plain "assert.sameValue(typeof Proxy.revocable,'function');post();" = false := by kernel_rfl

end Tests
end JsProof.Test262.ProxyCreate
