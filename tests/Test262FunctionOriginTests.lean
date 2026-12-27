import Test262FunctionOriginFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.FunctionOrigin.lexAll
#print axioms JsProof.Test262.FunctionOrigin.parse
#print axioms JsProof.Test262.FunctionOrigin.Chain.wrap
#print axioms JsProof.Test262.FunctionOrigin.Chain.choose
#print axioms JsProof.Test262.FunctionOrigin.Chain.read
#print axioms JsProof.Test262.FunctionOrigin.RealmOf
#print axioms JsProof.Test262.FunctionOrigin.Select
#print axioms JsProof.Test262.FunctionOrigin.compiled
#print axioms JsProof.Test262.FunctionOrigin.evaluated
#print axioms JsProof.Test262.FunctionOrigin.Factory.construct
#print axioms JsProof.Test262.FunctionOrigin.Factory.call
#print axioms JsProof.Test262.FunctionOrigin.Iterator.advance
#print axioms JsProof.Test262.FunctionOrigin.World.newTarget
#print axioms JsProof.Test262.FunctionOrigin.World.reflect
#print axioms JsProof.Test262.FunctionOrigin.World.produce
#print axioms JsProof.Test262.FunctionOrigin.World.parent
#print axioms JsProof.Test262.FunctionOrigin.World.instance
#print axioms JsProof.Test262.FunctionOrigin.Step
#print axioms JsProof.Test262.FunctionOrigin.Ran
#print axioms JsProof.Test262.FunctionOrigin.Program.run
#print axioms JsProof.Test262.FunctionOrigin.Program.check
#print axioms JsProof.Test262.FunctionOrigin.Pass
#print axioms JsProof.Test262.FunctionOrigin.realm_iff
#print axioms JsProof.Test262.FunctionOrigin.realm_unique
#print axioms JsProof.Test262.FunctionOrigin.wrapper_origin
#print axioms JsProof.Test262.FunctionOrigin.read_iff
#print axioms JsProof.Test262.FunctionOrigin.select_iff
#print axioms JsProof.Test262.FunctionOrigin.recursive_fallback
#print axioms JsProof.Test262.FunctionOrigin.bound_default
#print axioms JsProof.Test262.FunctionOrigin.proxy_forwards
#print axioms JsProof.Test262.FunctionOrigin.compile_origins
#print axioms JsProof.Test262.FunctionOrigin.generated_parent
#print axioms JsProof.Test262.FunctionOrigin.distinct_realms
#print axioms JsProof.Test262.FunctionOrigin.direct_fallback
#print axioms JsProof.Test262.FunctionOrigin.deferred
#print axioms JsProof.Test262.FunctionOrigin.generator_once
#print axioms JsProof.Test262.FunctionOrigin.check_guard
#print axioms JsProof.Test262.FunctionOrigin.step_iff
#print axioms JsProof.Test262.FunctionOrigin.execute_iff
#print axioms JsProof.Test262.FunctionOrigin.Ran.unique
#print axioms JsProof.Test262.FunctionOrigin.Step.count
#print axioms JsProof.Test262.FunctionOrigin.Ran.count
#print axioms JsProof.Test262.FunctionOrigin.check_iff
#print axioms JsProof.Test262.FunctionOrigin.pass
#print axioms JsProof.Test262.FunctionOrigin.recent
#print axioms JsProof.Test262.FunctionOrigin.isolated
#print axioms JsProof.Test262.FunctionOrigin.increment_iff
#print axioms JsProof.Test262.FunctionOrigin.increment_visible
#print axioms JsProof.Test262.FunctionOrigin.ordinary_activation
#print axioms JsProof.Test262.FunctionOrigin.generator_activation
#print axioms JsProof.Test262.FunctionOrigin.created_no_effect
#print axioms JsProof.Test262.FunctionOrigin.resume_effect
#print axioms JsProof.Test262.FunctionOrigin.target_resolved
#print axioms JsProof.Test262.FunctionOrigin.produced
#print axioms JsProof.Test262.FunctionOrigin.reflected
#print axioms JsProof.Test262.FunctionOrigin.declared_reflect
#print axioms JsProof.Test262.FunctionOrigin.host_fresh
#print axioms JsProof.Test262.FunctionOrigin.Step.hosts
#print axioms JsProof.Test262.FunctionOrigin.Ran.hosts
#print axioms JsProof.Test262.FunctionOrigin.success_hosts

namespace Tests

def accepted (n : Nat) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check n)

-- Successful definitions and assertions.
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1;'],C);assert.sameValue(Object.getPrototypeOf(f),r2.Function.prototype);assert.sameValue(Object.getPrototypeOf(f.prototype),r1.Object.prototype);assert(new f() instanceof r1.Object);assert.sameValue(r1.calls,1);assert.sameValue(r2.calls,0);" = true := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var G=r1.eval('(function* () {})').constructor;var C=new r2.Function();C.prototype=null;var f=Reflect.construct(G,['calls += 1;'],C);var g=f();assert.sameValue(r1.calls,0);assert(g instanceof r1.Object);g.next();assert.sameValue(r1.calls,1);g.next();assert.sameValue(r1.calls,1);assert.sameValue(r2.calls,0);" = true := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var g=r1.eval('(0, function* () {})'); var base=Object.getPrototypeOf(g.prototype); g.prototype=-0; var it=g();assert.sameValue(Object.getPrototypeOf(it),base);" = true := by kernel_rfl
example : accepted 4 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var r4=$262.createRealm().global;var C=new r1.Function();var wrap0=r2.Function.prototype.bind.call(C);var wrap1=r3.Function.prototype.bind.call(wrap0);var result=Reflect.construct(r4.Array,[],wrap1);assert.sameValue(Object.getPrototypeOf(result),r1.Array.prototype);" = true := by kernel_rfl
example : accepted 4 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var r4=$262.createRealm().global;var C=new r1.Function();C.prototype=null;var wrap0=new r2.Proxy(C,{});var wrap1=r3.Function.prototype.bind.call(wrap0);var result=Reflect.construct(r4.Date,[],wrap1);assert.sameValue(Object.getPrototypeOf(result),r1.Date.prototype);" = true := by kernel_rfl
example : accepted 3 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var C=new r1.Function();var wrap0=new r2.Proxy(C,{});var result=Reflect.construct(r3.Boolean,[],wrap0);assert.sameValue(Object.getPrototypeOf(result),C.prototype);" = true := by kernel_rfl
example : accepted 4 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var r4=$262.createRealm().global;var C=new r1.Function();var wrap0=new r2.Proxy(C,{});var wrap1=new r3.Proxy(wrap0,{});C.prototype=Infinity;var result=Reflect.construct(r4.Object,[],wrap1);assert.sameValue(Object.getPrototypeOf(result),r1.Object.prototype);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1;'],C);assert(new f() instanceof r2.Object);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1;'],C);assert.sameValue(Object.getPrototypeOf(f),r1.Function.prototype);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var G=r1.eval('(function* () {})').constructor;var C=new r2.Function();C.prototype=null;var f=Reflect.construct(G,['calls += 1;'],C);var g=f();assert.sameValue(r1.calls,1);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var G=r1.eval('(function* () {})').constructor;var C=new r2.Function();C.prototype=null;var f=Reflect.construct(G,['calls += 1;'],C);var g=f();g.next();assert.sameValue(r2.calls,1);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var G=r1.eval('(function* () {})').constructor;var C=new r2.Function();C.prototype=null;var f=Reflect.construct(G,['calls += 1;'],C);var g=f();g.next();g.next();assert.sameValue(r1.calls,2);" = false := by kernel_rfl
example : accepted 4 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var r4=$262.createRealm().global;var C=new r1.Function();var wrap0=r2.Function.prototype.bind.call(C);var wrap1=r3.Function.prototype.bind.call(wrap0);var result=Reflect.construct(r4.Array,[],wrap1);assert.sameValue(Object.getPrototypeOf(result),C.prototype);" = false := by kernel_rfl
example : accepted 4 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var r4=$262.createRealm().global;var C=new r1.Function();C.prototype=false;var wrap0=new r2.Proxy(C,{});var wrap1=r3.Function.prototype.bind.call(wrap0);var result=Reflect.construct(r4.Date,[],wrap1);assert.sameValue(Object.getPrototypeOf(result),r2.Date.prototype);" = false := by kernel_rfl
example : accepted 3 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var C=new r1.Function();var wrap0=new r2.Proxy(C,{});var result=Reflect.construct(r3.Boolean,[],wrap0);assert.sameValue(Object.getPrototypeOf(result),r1.Boolean.prototype);" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var x=new r2.Proxy(,{});" = false := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var C=new r1.Function(); C.prototype==null; assert( ;" = false := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var r=Reflect.construct(r1.Function,[],); assert.sameValue(r1.calls,,);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1; throw 1;'],C);assert(new f() instanceof r1.Object);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var G=r1.eval('(function* () {yield 1})').constructor;var C=new r2.Function();C.prototype=null;var f=Reflect.construct(G,['calls += 1;'],C);var g=f();assert(g instanceof r1.Object);" = false := by kernel_rfl
example : accepted 3 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var C=new r1.Function();C.prototype=false;var wrap0=new r2.Proxy(C,{get(){return null;}});var result=Reflect.construct(r3.Array,[],wrap0);assert.sameValue(Object.getPrototypeOf(result),r1.Array.prototype);" = false := by kernel_rfl
example : accepted 3 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var r3=$262.createRealm().global;var C=new r1.Function();C.prototype={};var wrap0=new r2.Proxy(C,{});var result=Reflect.construct(r3.Array,[],wrap0);assert.sameValue(Object.getPrototypeOf(result),C.prototype);" = false := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var r1 = new r1.Function();assert(r1 instanceof r1.Object);" = false := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var f=new r1.Function();assert.sameValue(r1.calls,0);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var C = new r1.Function();C.prototype=null; var x=Reflect.construct(r2.Array,['calls += 1;'],C);assert(x instanceof r1.Array);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;var C = new r1.Function();C.prototype=null;var x=Reflect.construct(r2.Object,[],C);" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1;'],C);assert.sameValue(r1.calls,0);ignored();" = false := by kernel_rfl
example : accepted 2 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var G=r1.eval('(function* () {})').constructor;var C=new r2.Function();C.prototype=null;var f=Reflect.construct(G,['calls += 1;'],C);var g=f();g.return();assert.sameValue(r1.calls,0);" = false := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var r=Reflect.construct(r1.Function,[],); assert.sameValue(r1.calls,);" = false := by kernel_rfl

-- The number of fresh realms is part of the certificate.
example : accepted 3 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1;'],C);assert.sameValue(Object.getPrototypeOf(f),r2.Function.prototype);assert.sameValue(Object.getPrototypeOf(f.prototype),r1.Object.prototype);assert(new f() instanceof r1.Object);assert.sameValue(r1.calls,1);assert.sameValue(r2.calls,0);" = false := by kernel_rfl
example : accepted 1 "var r1=$262.createRealm().global;var r2=$262.createRealm().global;r1.calls=0;r2.calls=0;var C=new r2.Function();C.prototype=undefined;var f=Reflect.construct(r1.Function,['calls += 1;'],C);assert.sameValue(Object.getPrototypeOf(f),r2.Function.prototype);assert.sameValue(Object.getPrototypeOf(f.prototype),r1.Object.prototype);assert(new f() instanceof r1.Object);assert.sameValue(r1.calls,1);assert.sameValue(r2.calls,0);" = false := by kernel_rfl

end Tests
end JsProof.Test262.FunctionOrigin
