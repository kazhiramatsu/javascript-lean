import Test262GeneratorMetaFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.GeneratorMeta.lexAll
#print axioms JsProof.Test262.GeneratorMeta.parse
#print axioms JsProof.Test262.GeneratorMeta.Dynamic.compile
#print axioms JsProof.Test262.GeneratorMeta.intrinsicHeap
#print axioms JsProof.Test262.GeneratorMeta.World.generator
#print axioms JsProof.Test262.GeneratorMeta.World.data
#print axioms JsProof.Test262.GeneratorMeta.World.instanceTest
#print axioms JsProof.Test262.GeneratorMeta.World.apply
#print axioms JsProof.Test262.GeneratorMeta.World.change
#print axioms JsProof.Test262.GeneratorMeta.World.inspect
#print axioms JsProof.Test262.GeneratorMeta.World.validator
#print axioms JsProof.Test262.GeneratorMeta.Term.eval
#print axioms JsProof.Test262.GeneratorMeta.Trial.run
#print axioms JsProof.Test262.GeneratorMeta.Probe.run
#print axioms JsProof.Test262.GeneratorMeta.Step
#print axioms JsProof.Test262.GeneratorMeta.Ran
#print axioms JsProof.Test262.GeneratorMeta.Program.run
#print axioms JsProof.Test262.GeneratorMeta.Program.check
#print axioms JsProof.Test262.GeneratorMeta.Pass
#print axioms JsProof.Test262.GeneratorMeta.unpack
#print axioms JsProof.Test262.GeneratorMeta.repack
#print axioms JsProof.Test262.GeneratorMeta.guarded
#print axioms JsProof.Test262.GeneratorMeta.Dynamic.separate
#print axioms JsProof.Test262.GeneratorMeta.Dynamic.no_parameters
#print axioms JsProof.Test262.GeneratorMeta.Dynamic.parameter_comma
#print axioms JsProof.Test262.GeneratorMeta.hidden_own
#print axioms JsProof.Test262.GeneratorMeta.deleteChecked
#print axioms JsProof.Test262.GeneratorMeta.entrust
#print axioms JsProof.Test262.GeneratorMeta.step_iff
#print axioms JsProof.Test262.GeneratorMeta.execute_iff
#print axioms JsProof.Test262.GeneratorMeta.Ran.unique
#print axioms JsProof.Test262.GeneratorMeta.Step.count
#print axioms JsProof.Test262.GeneratorMeta.Ran.count
#print axioms JsProof.Test262.GeneratorMeta.check_iff
#print axioms JsProof.Test262.GeneratorMeta.pass
#print axioms JsProof.Test262.GeneratorMeta.data_get
#print axioms JsProof.Test262.GeneratorMeta.ancestor_iff
#print axioms JsProof.Test262.GeneratorMeta.Chain.unique
#print axioms JsProof.Test262.GeneratorMeta.fresh_role
#print axioms JsProof.Test262.GeneratorMeta.fresh_other
#print axioms JsProof.Test262.GeneratorMeta.generated
#print axioms JsProof.Test262.GeneratorMeta.generator_slot
#print axioms JsProof.Test262.GeneratorMeta.generator_no_backlink
#print axioms JsProof.Test262.GeneratorMeta.different_nodes
#print axioms JsProof.Test262.GeneratorMeta.generated_distinct
#print axioms JsProof.Test262.GeneratorMeta.installed
#print axioms JsProof.Test262.GeneratorMeta.testedWrite
#print axioms JsProof.Test262.GeneratorMeta.probed
#print axioms JsProof.Test262.GeneratorMeta.verified
#print axioms JsProof.Test262.GeneratorMeta.standard_methods
#print axioms JsProof.Test262.GeneratorMeta.method_metadata
#print axioms JsProof.Test262.GeneratorMeta.never_constructor
#print axioms JsProof.Test262.GeneratorMeta.bad_receiver
#print axioms JsProof.Test262.GeneratorMeta.primitive_rejected
#print axioms JsProof.Test262.GeneratorMeta.proto_rejected
#print axioms JsProof.Test262.GeneratorMeta.generator_rejected
#print axioms JsProof.Test262.GeneratorMeta.prototype_rejected
#print axioms JsProof.Test262.GeneratorMeta.fresh_error
#print axioms JsProof.Test262.GeneratorMeta.rethrow_distinct
#print axioms JsProof.Test262.GeneratorMeta.starts
#print axioms JsProof.Test262.GeneratorMeta.activated
#print axioms JsProof.Test262.GeneratorMeta.fallback
#print axioms JsProof.Test262.GeneratorMeta.capture_on_next
#print axioms JsProof.Test262.GeneratorMeta.finish

namespace Tests

def accepted (helper : Helpers) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helper)

-- Successful definitions and assertions.
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(P.constructor,B);assert.sameValue(Factory.prototype,B);assert.sameValue(typeof B,\"object\");" = true := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;var old=task();var first=task.prototype;task.prototype=null;var later=task();assert.sameValue(Object.getPrototypeOf(old),first);assert.sameValue(Object.getPrototypeOf(later),P);" = true := by kernel_rfl
example : accepted .plain "function*g(){}function*h(){}assert(g.prototype!==h.prototype);assert(g() instanceof g);assert(!(h() instanceof g));" = true := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;var f=Factory(\"x, y\",\"yield x+y;\");var g=f(3,4);var first=g.next();assert.sameValue(first.value,7);assert.sameValue(g.next().done,true);" = true := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(Factory(\"x\").length,0);assert.sameValue(Factory(\"x\",\"\").length,1);assert.sameValue(new Factory(\"x\",\"z\",\"\").length,2);" = true := by kernel_rfl
example : accepted .plain "var capture;function* worker(){capture=this;}var host={run:worker};var it=host.run();assert.sameValue(capture,undefined);it.next();assert.sameValue(capture,host);" = true := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.throws(TypeError,function(){P.throw.call(task.prototype,3);});" = true := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;var f=new Factory();assert.throws(TypeError,function(){return f.caller;});assert.throws(TypeError,function(){f.arguments={};});" = true := by kernel_rfl
example : accepted .plain "var m={*work(){}}.work;assert.throws(TypeError,function(){new m();});assert.sameValue(typeof m.prototype,\"object\");" = true := by kernel_rfl
example : accepted .property "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;verifyProperty(P,\"next\",{writable:true,enumerable:false,configurable:true});assert(!P.hasOwnProperty(\"next\"));" = true := by kernel_rfl
example : accepted .property "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;verifyProperty(task,\"prototype\",{writable:true,enumerable:false,configurable:false});assert(task.hasOwnProperty(\"prototype\"));" = true := by kernel_rfl
example : accepted .ctor "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(isConstructor(P.next),false);assert.throws(TypeError,()=>{function*gg(){}let iter=gg();new iter.next();});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(typeof B,\"function\");" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(P.constructor,Factory);" = false := by kernel_rfl
example : accepted .plain "function*g(){}function*h(){}assert(h() instanceof g);" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(Factory(\"x\").length,1);" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(Factory(\"x\",\"y\",\"yield y+x;\")(2,6).next().value,4);" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.throws(TypeError,function(){P.next.call(task());});" = false := by kernel_rfl
example : accepted .property "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;verifyProperty(P,\"next\",{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted .property "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;verifyProperty(task,\"prototype\",{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted .ctor "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(isConstructor(P.throw),true);" = false := by kernel_rfl
example : accepted .property "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;verifyProperty(P,\"next\",{writable:true,enumerable:false,configurable:true});assert(P.hasOwnProperty(\"next\"));" = false := by kernel_rfl
example : accepted .plain "var cap;function*g(){cap=this;}var o={f:g};var it=o.f();assert.sameValue(cap,o);" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted .plain "function*g(){}assert(g.prototype ! == g.prototype);" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.sameValue(typeof g.prototype,\"object\");!" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.throws(TypeError,()/*\n*/=>{new g();});" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.throws(TypeError,()=>{function*f(){}let i=f();new i.return();}});" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.sameValue(g..length,0);" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.sameValue(g.length,0) assert(g() instanceof g);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.throws(TypeError,function(){return/*\n*/ task.caller;});" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(Factory(\"x = yield\",\"\").length,1);" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(Factory(\"x/*\",\"*/y\",\"\").length,1);" = false := by kernel_rfl
example : accepted .plain "function* task(){}var B=Object.getPrototypeOf(task);var Factory=B.constructor;var P=B.prototype;assert.sameValue(Factory(\"x\",\"yield\\nx;\")(4).next().value,4);" = false := by kernel_rfl
example : accepted .plain "var isConstructor=function(){};assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted .plain "function*Object(){}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted .plain "function*g(){yield 1;}assert(g() instanceof g);" = false := by kernel_rfl
example : accepted .plain "function*g(){}var g;assert(g() instanceof g);" = false := by kernel_rfl
example : accepted .plain "var m={*a(){},b(){}};assert.sameValue(m.a.name,\"a\");" = false := by kernel_rfl
example : accepted .plain "var Object={};assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted .plain "var t=Object.getPrototypeOf(function*(){});assert.sameValue(t.missing,undefined);" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.throws(TypeError,function(){var g=new g();});" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.throws(TypeError,()=>{function*h(){}let i=g();new i.next();});" = false := by kernel_rfl
example : accepted .plain "function*g(){}assert.sameValue(g.length,0);if(false)unknown();" = false := by kernel_rfl

example : accepted .plain "function*g(){}verifyNotWritable(g,'name');" = false := by kernel_rfl

example : accepted .plain "function*g(){}assert.sameValue(isConstructor(g().next),false);" =
    false := by kernel_rfl

example : accepted .property "function*g(){}assert.sameValue(isConstructor(g().next),false);" =
    false := by kernel_rfl

example : accepted .ctor "function*g(){}verifyNotWritable(g,'name');" = false := by kernel_rfl

end Tests
end JsProof.Test262.GeneratorMeta
