import Test262ProxyCallFacts
import Test262Reflexivity

/-!
Synthetic Script regressions. The helper environment is selected independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ProxyCall.lexAll
#print axioms JsProof.Test262.ProxyCall.parse
#print axioms JsProof.Test262.ProxyCall.Read.name
#print axioms JsProof.Test262.ProxyCall.Read.setup
#print axioms JsProof.Test262.ProxyCall.Read.result
#print axioms JsProof.Test262.ProxyCall.Read.request
#print axioms JsProof.Test262.ProxyCall.Frame.resolve
#print axioms JsProof.Test262.ProxyCall.Frame.evaluate
#print axioms JsProof.Test262.ProxyCall.StoreState.initial
#print axioms JsProof.Test262.ProxyCall.StoreState.reserve
#print axioms JsProof.Test262.ProxyCall.Setup.start
#print axioms JsProof.Test262.ProxyCall.observe
#print axioms JsProof.Test262.ProxyCall.Verified
#print axioms JsProof.Test262.ProxyCall.Operation.arguments
#print axioms JsProof.Test262.ProxyCall.Operation.called
#print axioms JsProof.Test262.ProxyCall.Operation.frame
#print axioms JsProof.Test262.ProxyCall.compareValues
#print axioms JsProof.Test262.ProxyCall.reaches
#print axioms JsProof.Test262.ProxyCall.route
#print axioms JsProof.Test262.ProxyCall.perform
#print axioms JsProof.Test262.ProxyCall.Instruction
#print axioms JsProof.Test262.ProxyCall.Performed
#print axioms JsProof.Test262.ProxyCall.leave
#print axioms JsProof.Test262.ProxyCall.finish
#print axioms JsProof.Test262.ProxyCall.Invoked
#print axioms JsProof.Test262.ProxyCall.invoke
#print axioms JsProof.Test262.ProxyCall.Dispatched
#print axioms JsProof.Test262.ProxyCall.dispatch
#print axioms JsProof.Test262.ProxyCall.step
#print axioms JsProof.Test262.ProxyCall.Step
#print axioms JsProof.Test262.ProxyCall.Ran
#print axioms JsProof.Test262.ProxyCall.Program.run
#print axioms JsProof.Test262.ProxyCall.Program.check
#print axioms JsProof.Test262.ProxyCall.Pass
#print axioms JsProof.Test262.ProxyCall.observe_iff
#print axioms JsProof.Test262.ProxyCall.arguments_target
#print axioms JsProof.Test262.ProxyCall.call_this
#print axioms JsProof.Test262.ProxyCall.apply_args
#print axioms JsProof.Test262.ProxyCall.construct_args
#print axioms JsProof.Test262.ProxyCall.define_args
#print axioms JsProof.Test262.ProxyCall.write_args
#print axioms JsProof.Test262.ProxyCall.read_args
#print axioms JsProof.Test262.ProxyCall.instruction_iff
#print axioms JsProof.Test262.ProxyCall.perform_iff
#print axioms JsProof.Test262.ProxyCall.invoke_iff
#print axioms JsProof.Test262.ProxyCall.dispatch_iff
#print axioms JsProof.Test262.ProxyCall.receive_iff
#print axioms JsProof.Test262.ProxyCall.step_iff
#print axioms JsProof.Test262.ProxyCall.execute_iff
#print axioms JsProof.Test262.ProxyCall.Ran.unique
#print axioms JsProof.Test262.ProxyCall.check_iff
#print axioms JsProof.Test262.ProxyCall.pass
#print axioms JsProof.Test262.ProxyCall.for_child
#print axioms JsProof.Test262.ProxyCall.forwarded_receiver
#print axioms JsProof.Test262.ProxyCall.blocked_receiver
#print axioms JsProof.Test262.ProxyCall.inherited_write
#print axioms JsProof.Test262.ProxyCall.Invoked.trace
#print axioms JsProof.Test262.ProxyCall.Dispatched.inherited_write
#print axioms JsProof.Test262.ProxyCall.descriptor_fresh
#print axioms JsProof.Test262.ProxyCall.descriptor_ne_input
#print axioms JsProof.Test262.ProxyCall.argument_array_fresh
#print axioms JsProof.Test262.ProxyCall.assignment
#print axioms JsProof.Test262.ProxyCall.assignment_requires

namespace Tests

def accepts (h : Bool) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check h)

-- Both required variants succeed.
example : accepts true "var seen;var t={};var h=allowProxyTraps({set:function(t,k,v,receiver){seen=receiver;return true;}});var p=new Proxy(t,h);var q=Object.create(p);q.a=4;assert.sameValue(seen,q);" = true := by kernel_rfl
example : accepts false "var seen;var t={};var h=allowProxyTraps({set:function(t,k,v,receiver){seen=receiver;return true;}});var p=new Proxy(t,h);var q=Object.create(p);q.a=4;assert.sameValue(seen,q);" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={set:function(t,k,v,receiver){seen=receiver;return true;}};var p=new Proxy(t,h);var q=new Array(1);Object.setPrototypeOf(q,p);assert.sameValue(q[0]=4,4);assert.sameValue(seen,q);" = true := by kernel_rfl
example : accepts false "var seen;var t={};var h={get:function(t,k,r){seen=k;return 4;}};var p=new Proxy(t,h);p.q;assert.sameValue(seen,'q');" = true := by kernel_rfl
example : accepts false "var seen;var t={};var h={defineProperty:function(a,b,d){seen=d;return true;}};var p=new Proxy(t,h);var d={value:4};Object.defineProperty(p,'x',d);assert.sameValue(seen.value,4);assert.sameValue(Object.keys(seen).length,1);" = true := by kernel_rfl
example : accepts false "var seen;function t(){}var h={apply:function(t,c,args){seen=args;return c;}};var p=new Proxy(t,h);var got=p.call(t,NaN,-0);assert.sameValue(got,t);assert.sameValue(seen[0],NaN);assert.sameValue(seen[1],-0);" = true := by kernel_rfl
example : accepts false "var seen;function X(){}function Y(){}var t=function(){};var h={construct:function(t,a,c){seen=c;return {};}};var p=new Proxy(t,h);var obj=Reflect.construct(p,[1],Y);assert.sameValue(seen,Y);" = true := by kernel_rfl
example : accepts true "var seen;var t={};var h=allowProxyTraps({has:function(x,k){seen=k;return false;}});var p=new Proxy(t,h);var q=Object.create(p);assert.sameValue('word' in q,false);assert.sameValue(seen,'word');" = true := by kernel_rfl
example : accepts false "var seen;var t={};var h=allowProxyTraps({has:function(x,k){seen=k;return false;}});var p=new Proxy(t,h);var q=Object.create(p);assert.sameValue('word' in q,false);assert.sameValue(seen,'word');" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={get:function(t,k,r){seen=r;return 4;}};var p=new Proxy(t,h);var q=Object.create(p);var result=q.value;assert.sameValue(seen,q);assert.sameValue(result,4);" = true := by kernel_rfl
example : accepts true "var t={x:1};var h=allowProxyTraps({ownKeys:function(t){return Object.keys(t);}});var p=new Proxy(t,h);var a=Object.getOwnPropertyNames(p);assert.sameValue(a.length,1);" = true := by kernel_rfl
example : accepts false "var t={x:1};var h=allowProxyTraps({ownKeys:function(t){return Object.keys(t);}});var p=new Proxy(t,h);var a=Object.getOwnPropertyNames(p);assert.sameValue(a.length,1);" = false := by kernel_rfl

-- A mismatch prevents certification.
example : accepts true "var seen;var t={};var h=allowProxyTraps({set:function(t,k,v,receiver){seen=receiver;return true;}});var p=new Proxy(t,h);var q=Object.create(p);q.a=4;assert.sameValue(seen,p);" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={set:function(t,k,v,receiver){seen=receiver;return true;}};var p=new Proxy(t,h);var q=new Array(1);Object.setPrototypeOf(q,p);assert.sameValue(q[0]=4,true);" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={get:function(t,k,r){seen=k;return 4;}};var p=new Proxy(t,h);p.q;assert.sameValue(seen,'fault');" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={defineProperty:function(a,b,d){seen=d;return true;}};var p=new Proxy(t,h);var d={value:4};Object.defineProperty(p,'x',d);assert.sameValue(seen,d);assert.sameValue(Object.keys(seen).length,1);" = false := by kernel_rfl
example : accepts false "var seen;function t(){}var h={apply:function(t,c,args){seen=args;return c;}};var p=new Proxy(t,h);var got=p.call(t,NaN,-0);assert.sameValue(got,t);assert.sameValue(seen[0],NaN);assert.sameValue(seen[1],0);" = false := by kernel_rfl
example : accepts false "var seen;function X(){}function Y(){}var t=function(){};var h={construct:function(t,a,c){seen=c;return {};}};var p=new Proxy(t,h);var obj=Reflect.construct(p,[1],Y);assert.sameValue(seen,p);" = false := by kernel_rfl
example : accepts true "var seen;var t={};var h=allowProxyTraps({has:function(x,k){seen=k;return false;}});var p=new Proxy(t,h);var q=Object.create(p);assert.sameValue('word' in q,true);assert.sameValue(seen,'word');" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={get:function(t,k,r){seen=r;return 4;}};var p=new Proxy(t,h);var q=Object.create(p);var result=q.value;assert.sameValue(seen,p);assert.sameValue(result,4);" = false := by kernel_rfl
example : accepts true "var t={x:1};var h=allowProxyTraps({ownKeys:function(t){return Object.keys(t);}});var p=new Proxy(t,h);var a=Object.keys(p);assert.sameValue(a.length,1);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts false "var seen;var t={};var h={defineProperty:function(a,b,d){seen=d;throw\ntrue;}};var p=new Proxy(t,h);var d={value:4};Object.defineProperty(p,'x',d);assert.sameValue(seen.value,4);assert.sameValue(Object.keys(seen).length,1);" = false := by kernel_rfl
example : accepts false "var seen;function X(){}function Y(){}var t=function(){};var h={construct:function(t,,c){seen=c;return {};}};var p=new Proxy(t,h);var obj=Reflect.construct(p,[1],Y);assert.sameValue(seen,Y);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts false "var seen;var t={};var h={set:function(t,k,v,receiver){seen=receiver;return true;}};var p=new Proxy(t,h);var q=[undefined];Object.setPrototypeOf(q,p);q[0]=4;assert.sameValue(seen,undefined);" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={set:function(t,k,v,receiver){seen=receiver;return true;}};var p=new Proxy(t,h);var q=new Array(1);Object.setPrototypeOf(q,p);q.length=0;assert.sameValue(seen,undefined);" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={set:function(t,k,v,receiver){seen=receiver;return/*\n*/true;}};var p=new Proxy(t,h);p.a=1;assert.sameValue(seen,p);" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={get:function(t,k,r){seen=k;return 4;}};var p=new Proxy(t,h);assert.sameValue(seen,undefined);" = false := by kernel_rfl
example : accepts true "var seen,allowProxyTraps;var t={};var h={get:function(t,k,r){seen=k;return 4;}};var p=new Proxy(t,h);p.x;assert.sameValue(seen,'x');" = false := by kernel_rfl
example : accepts true "var seen;var t={};var h={get:function(t,k,allowProxyTraps){seen=k;return 4;}};var p=new Proxy(t,h);p.x;assert.sameValue(seen,'x');" = false := by kernel_rfl
example : accepts false "var seen,Proxy;var t={};var h={get:function(t,k,r){seen=k;return 4;}};var p=new Proxy(t,h);p.x;assert.sameValue(seen,'x');" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={get:function(t,k,r){seen=k;return +seen;}};var p=new Proxy(t,h);p.x;assert.sameValue(seen,'x');" = false := by kernel_rfl
example : accepts false "var seen;var t={};var h={set:function(t,k,v,receiver){seen=receiver;return false;}};var p=new Proxy(t,h);p.x=4;assert.sameValue(seen,p);" = false := by kernel_rfl

end Tests
end JsProof.Test262.ProxyCall
