import Test262SmSuperRefusal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperRefusal.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "Object.defineProperty(Object.prototype,'prop',{writable:false});class A{constructor(){super.prop=9;}}assert.throws(TypeError,()=>new A());({test(){super.prop=8;}}).test();assert.sameValue(Object.prototype.prop,undefined);" = some true := by kernel_rfl
example : inspect true "Object.defineProperty(Object.prototype,'prop',{writable:false});class A{constructor(){super.prop=9;}}assert.throws(TypeError,()=>new A());({test(){super.prop=8;}}).test();assert.sameValue(Object.prototype.prop,undefined);" = some false := by kernel_rfl
example : inspect true "class A{constructor(){Object.defineProperty(this,'prop1',{configurable:true,writable:false,value:7});Object.defineProperty(this,'prop2',{configurable:true,get:function(){return 19}});Object.defineProperty(this,'prop3',{configurable:true,set:function(v){}});Object.defineProperty(this,'prop4',{configurable:true,get:function(){return 42},set:function(v){}});}f1(){super.prop1=10}f2(){super.prop2=11}f3(){super.prop3=12}f4(){super.prop4=13}} var x=new A();assert.throws(TypeError,()=>x.f1());assert.sameValue(x.prop1,7);assert.throws(TypeError,()=>x.f2());assert.sameValue(x.prop2,19);assert.throws(TypeError,()=>x.f3());assert.sameValue(x.prop3,undefined);assert.throws(TypeError,()=>x.f4());assert.sameValue(x.prop4,42);" = some true := by kernel_rfl
example : inspect false "class A{constructor(){Object.defineProperty(this,'prop1',{configurable:true,writable:false,value:7});Object.defineProperty(this,'prop2',{configurable:true,get:function(){return 19}});Object.defineProperty(this,'prop3',{configurable:true,set:function(v){}});Object.defineProperty(this,'prop4',{configurable:true,get:function(){return 42},set:function(v){}});}f1(){super.prop1=10}f2(){super.prop2=11}f3(){super.prop3=12}f4(){super.prop4=13}} var x=new A();assert.throws(TypeError,()=>x.f1());assert.sameValue(x.prop1,7);assert.throws(TypeError,()=>x.f2());assert.sameValue(x.prop2,19);assert.throws(TypeError,()=>x.f3());assert.sameValue(x.prop3,undefined);assert.throws(TypeError,()=>x.f4());assert.sameValue(x.prop4,0);" = some false := by kernel_rfl
example : inspect false "class A{constructor(){Object.defineProperty(this,'prop1',{configurable:true,writable:false,value:7});Object.defineProperty(this,'prop2',{configurable:true,get:function(){return 19}});Object.defineProperty(this,'prop3',{configurable:true,set:function(v){}});Object.defineProperty(this,'prop4',{configurable:true,get:function(){return 42},set:function(v){}});}f1(){super.prop1=10}f3(){super.prop2=11}f3(){super.prop3=12}f4(){super.prop4=13}} var x=new A();assert.throws(TypeError,()=>x.f1());assert.sameValue(x.prop1,7);assert.throws(TypeError,()=>x.f2());assert.sameValue(x.prop2,19);assert.throws(TypeError,()=>x.f3());assert.sameValue(x.prop3,undefined);assert.throws(TypeError,()=>x.f4());assert.sameValue(x.prop4,42);" = none := by kernel_rfl
example : inspect false "Object.defineProperty(Object.prototype,'prop',{writable:true});class A{constructor(){super.prop=9;}}assert.throws(TypeError,()=>new A());({test(){super.prop=8;}}).test();assert.sameValue(Object.prototype.prop,undefined);" = none := by kernel_rfl
example : inspect false "Object.defineProperty(Object.prototype,'prop',{writable:false});class A{constructor(){this.prop=9;}}assert.throws(TypeError,()=>new A());({test(){super.prop=8;}}).test();assert.sameValue(Object.prototype.prop,undefined);" = none := by kernel_rfl
example : inspect true "class A{constructor(){Object.defineProperty(this,'prop1',{configurable:true,writable:false,value:7});Object.defineProperty(this,'prop2',{configurable:true,get:function(){return\n19}});Object.defineProperty(this,'prop3',{configurable:true,set:function(v){}});Object.defineProperty(this,'prop4',{configurable:true,get:function(){return 42},set:function(v){}});}f1(){super.prop1=10}f2(){super.prop2=11}f3(){super.prop3=12}f4(){super.prop4=13}} var x=new A();assert.throws(TypeError,()=>x.f1());assert.sameValue(x.prop1,7);assert.throws(TypeError,()=>x.f2());assert.sameValue(x.prop2,19);assert.throws(TypeError,()=>x.f3());assert.sameValue(x.prop3,undefined);assert.throws(TypeError,()=>x.f4());assert.sameValue(x.prop4,42);" = none := by kernel_rfl
example : inspect false "Object.defineProperty(Object.prototype,'prop',{writable:false});class A{constructor(){super.prop=9;}}assert.throws(TypeError,()=>new A());({test(){super.prop=8;}}).test();assert.sameValue(Object.prototype.prop,undefined);null" = none := by kernel_rfl

end JsProof.Test262.SmSuperRefusal.Tests

#print axioms JsProof.Test262.SmSuperRefusal.lex
#print axioms JsProof.Test262.SmSuperRefusal.Values3
#print axioms JsProof.Test262.SmSuperRefusal.Trial
#print axioms JsProof.Test262.SmSuperRefusal.Program
#print axioms JsProof.Test262.SmSuperRefusal.define
#print axioms JsProof.Test262.SmSuperRefusal.slot
#print axioms JsProof.Test262.SmSuperRefusal.defined
#print axioms JsProof.Test262.SmSuperRefusal.getter
#print axioms JsProof.Test262.SmSuperRefusal.setter
#print axioms JsProof.Test262.SmSuperRefusal.definitions
#print axioms JsProof.Test262.SmSuperRefusal.assign
#print axioms JsProof.Test262.SmSuperRefusal.attempt
#print axioms JsProof.Test262.SmSuperRefusal.typeFailure
#print axioms JsProof.Test262.SmSuperRefusal.check
#print axioms JsProof.Test262.SmSuperRefusal.checkNumber
#print axioms JsProof.Test262.SmSuperRefusal.own
#print axioms JsProof.Test262.SmSuperRefusal.inherited
#print axioms JsProof.Test262.SmSuperRefusal.parse
#print axioms JsProof.Test262.SmSuperRefusal.action
#print axioms JsProof.Test262.SmSuperRefusal.result
#print axioms JsProof.Test262.SmSuperRefusal.Fails
#print axioms JsProof.Test262.SmSuperRefusal.refuses
#print axioms JsProof.Test262.SmSuperRefusal.Fails.strict
#print axioms JsProof.Test262.SmSuperRefusal.Fails.sloppy
#print axioms JsProof.Test262.SmSuperRefusal.readonly
#print axioms JsProof.Test262.SmSuperRefusal.conflict
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.fields
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.root
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.locked
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.cl
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.instanceOf
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.test
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.constructor
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.Trace
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.run
#print axioms JsProof.Test262.SmSuperRefusal.Inherited.strict_stops
#print axioms JsProof.Test262.SmSuperRefusal.Own.home
#print axioms JsProof.Test262.SmSuperRefusal.Own.p1
#print axioms JsProof.Test262.SmSuperRefusal.Own.p2
#print axioms JsProof.Test262.SmSuperRefusal.Own.p3
#print axioms JsProof.Test262.SmSuperRefusal.Own.p4
#print axioms JsProof.Test262.SmSuperRefusal.Own.cls
#print axioms JsProof.Test262.SmSuperRefusal.Own.start
#print axioms JsProof.Test262.SmSuperRefusal.Own.first
#print axioms JsProof.Test262.SmSuperRefusal.Own.second
#print axioms JsProof.Test262.SmSuperRefusal.Own.third
#print axioms JsProof.Test262.SmSuperRefusal.Own.ready
#print axioms JsProof.Test262.SmSuperRefusal.Own.Class
#print axioms JsProof.Test262.SmSuperRefusal.Own.prepared
#print axioms JsProof.Test262.SmSuperRefusal.Own.data
#print axioms JsProof.Test262.SmSuperRefusal.Own.getOnly
#print axioms JsProof.Test262.SmSuperRefusal.Own.setOnly
#print axioms JsProof.Test262.SmSuperRefusal.Own.pair
#print axioms JsProof.Test262.SmSuperRefusal.Own.x1
#print axioms JsProof.Test262.SmSuperRefusal.Own.x2
#print axioms JsProof.Test262.SmSuperRefusal.Own.x3
#print axioms JsProof.Test262.SmSuperRefusal.Own.x4
#print axioms JsProof.Test262.SmSuperRefusal.Own.after1
#print axioms JsProof.Test262.SmSuperRefusal.Own.f1
#print axioms JsProof.Test262.SmSuperRefusal.Own.f2
#print axioms JsProof.Test262.SmSuperRefusal.Own.f3
#print axioms JsProof.Test262.SmSuperRefusal.Own.f4
#print axioms JsProof.Test262.SmSuperRefusal.Own.after2
#print axioms JsProof.Test262.SmSuperRefusal.Own.after3
#print axioms JsProof.Test262.SmSuperRefusal.Own.instanceHeap
#print axioms JsProof.Test262.SmSuperRefusal.Own.Applied
#print axioms JsProof.Test262.SmSuperRefusal.Own.put
#print axioms JsProof.Test262.SmSuperRefusal.Own.body
#print axioms JsProof.Test262.SmSuperRefusal.Own.Created
#print axioms JsProof.Test262.SmSuperRefusal.Own.applied
#print axioms JsProof.Test262.SmSuperRefusal.Own.create
#print axioms JsProof.Test262.SmSuperRefusal.Own.calls
#print axioms JsProof.Test262.SmSuperRefusal.Own.Probe
#print axioms JsProof.Test262.SmSuperRefusal.Own.Ready
#print axioms JsProof.Test262.SmSuperRefusal.Own.Ready.kept
#print axioms JsProof.Test262.SmSuperRefusal.Own.Ready.failed
#print axioms JsProof.Test262.SmSuperRefusal.Own.one
#print axioms JsProof.Test262.SmSuperRefusal.Own.two
#print axioms JsProof.Test262.SmSuperRefusal.Own.three
#print axioms JsProof.Test262.SmSuperRefusal.Own.four
#print axioms JsProof.Test262.SmSuperRefusal.Own.Trace
#print axioms JsProof.Test262.SmSuperRefusal.Own.run
#print axioms JsProof.Test262.SmSuperRefusal.comparisons
#print axioms JsProof.Test262.SmSuperRefusal.Matches
#print axioms JsProof.Test262.SmSuperRefusal.comparisons_iff
#print axioms JsProof.Test262.SmSuperRefusal.approved
#print axioms JsProof.Test262.SmSuperRefusal.Runs
#print axioms JsProof.Test262.SmSuperRefusal.approved_iff
#print axioms JsProof.Test262.SmSuperRefusal.Pass
#print axioms JsProof.Test262.SmSuperRefusal.verified
#print axioms JsProof.Test262.SmSuperRefusal.both
#print axioms JsProof.Test262.SmSuperRefusal.Pass.replay
