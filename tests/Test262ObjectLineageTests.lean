import Test262ObjectLineagePrimitive
import Test262Reflexivity

/-!
Synthetic Script regressions. Check prototype identity, argument order, ordinary and derived construction, type errors and declaration order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Lineage.direct_iff
#print axioms JsProof.Objects.Lineage.object_agrees
#print axioms JsProof.Objects.Lineage.reflect_primitive
#print axioms JsProof.Objects.Lineage.nullish
#print axioms JsProof.Objects.Lineage.primitive_first
#print axioms JsProof.Objects.Lineage.boxed_prototype
#print axioms JsProof.Objects.Lineage.primitive_get
#print axioms JsProof.Objects.Lineage.reach_iff
#print axioms JsProof.Objects.Lineage.contains_iff
#print axioms JsProof.Objects.Lineage.contains_total
#print axioms JsProof.Objects.Lineage.object_test
#print axioms JsProof.Objects.Lineage.irreflexive
#print axioms JsProof.Objects.Lineage.preserved_path
#print axioms JsProof.Objects.Lineage.fresh_miss
#print axioms JsProof.Objects.Lineage.primitive_receiver
#print axioms JsProof.Test262.ObjectLineage.lexAll
#print axioms JsProof.Test262.ObjectLineage.parse
#print axioms JsProof.Test262.ObjectLineage.initial
#print axioms JsProof.Test262.ObjectLineage.query
#print axioms JsProof.Test262.ObjectLineage.membership
#print axioms JsProof.Test262.ObjectLineage.construct
#print axioms JsProof.Test262.ObjectLineage.objectConstruction
#print axioms JsProof.Test262.ObjectLineage.ordinaryCreate
#print axioms JsProof.Test262.ObjectLineage.install
#print axioms JsProof.Test262.ObjectLineage.Evaluates
#print axioms JsProof.Test262.ObjectLineage.evaluate_iff
#print axioms JsProof.Test262.ObjectLineage.Evaluates.unique
#print axioms JsProof.Test262.ObjectLineage.step_iff
#print axioms JsProof.Test262.ObjectLineage.Prepared.unique
#print axioms JsProof.Test262.ObjectLineage.Ran.focus
#print axioms JsProof.Test262.ObjectLineage.Program.check
#print axioms JsProof.Test262.ObjectLineage.run_iff
#print axioms JsProof.Test262.ObjectLineage.check_iff
#print axioms JsProof.Test262.ObjectLineage.pass
#print axioms JsProof.Test262.ObjectLineage.Pass.calls
#print axioms JsProof.Objects.Lineage.coercion_cases
#print axioms JsProof.Objects.Lineage.reflect_error
#print axioms JsProof.Objects.Lineage.object_error
#print axioms JsProof.Objects.Lineage.receiver_error
#print axioms JsProof.Test262.ObjectLineage.Fresh.kept
#print axioms JsProof.Test262.ObjectLineage.descriptor_prototype
#print axioms JsProof.Test262.ObjectLineage.Fresh.defined
#print axioms JsProof.Test262.ObjectLineage.Fresh.defined_all
#print axioms JsProof.Test262.ObjectLineage.Fresh.empty
#print axioms JsProof.Test262.ObjectLineage.Fresh.installed
#print axioms JsProof.Test262.ObjectLineage.create_prototype
#print axioms JsProof.Test262.ObjectLineage.selected
#print axioms JsProof.Test262.ObjectLineage.new_target
#print axioms JsProof.Test262.ObjectLineage.forwards
#print axioms JsProof.Test262.ObjectLineage.subclass_fresh
#print axioms JsProof.Test262.ObjectLineage.bad_target
#print axioms JsProof.Test262.ObjectLineage.bad_new_target
#print axioms JsProof.Test262.ObjectLineage.body_runs
#print axioms JsProof.Test262.ObjectLineage.direct_parent
#print axioms JsProof.Test262.ObjectLineage.empty_failed
#print axioms JsProof.Test262.ObjectLineage.install_failed
#print axioms JsProof.Test262.ObjectLineage.create_error
#print axioms JsProof.Test262.ObjectLineage.Step.object_error
#print axioms JsProof.Test262.ObjectLineage.Step.reflect_error
#print axioms JsProof.Test262.ObjectLineage.Step.receiver_error
#print axioms JsProof.Test262.ObjectLineage.object_no_error
#print axioms JsProof.Test262.ObjectLineage.native_no_error
#print axioms JsProof.Test262.ObjectLineage.construct_error
#print axioms JsProof.Test262.ObjectLineage.Step.reflected_error
#print axioms JsProof.Test262.ObjectLineage.construct_error_iff
#print axioms JsProof.Test262.ObjectLineage.constructible_rejectors
#print axioms JsProof.Test262.ObjectLineage.agrees
#print axioms JsProof.Test262.ObjectLineage.linked
#print axioms JsProof.Test262.ObjectLineage.before_conversion
#print axioms JsProof.Test262.ObjectLineage.agrees_helper

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "assert.sameValue(Object.getPrototypeOf(-0),Number.prototype); assert.sameValue(Object.getPrototypeOf(NaN),Number.prototype);" = true := by kernel_rfl
example : accepts "assert.sameValue(Object.getPrototypeOf(17n),BigInt.prototype); assert.sameValue(Object.getPrototypeOf(Symbol(2)),Symbol.prototype);" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Reflect.getPrototypeOf(17n);}); assert.throws(TypeError,function(){Object.getPrototypeOf();});" = true := by kernel_rfl
example : accepts "assert.sameValue(Object.prototype.isPrototypeOf.call(null,0),false); assert.throws(TypeError,function(){Object.prototype.isPrototypeOf.call(null,{});});" = true := by kernel_rfl
example : accepts "var o={}; var a=Object.create(o);var b=Object.create(a);assert(o.isPrototypeOf(b));assert.sameValue(o.isPrototypeOf(o),false);assert.sameValue(b.isPrototypeOf(a),false);" = true := by kernel_rfl
example : accepts "var o=Object.create(null);assert.sameValue(Reflect.getPrototypeOf(o),null);assert.sameValue(Object.prototype.isPrototypeOf(o),false);" = true := by kernel_rfl
example : accepts "var p={}; var o=Object.create(p,{prototype:{value:false},x:{value:8}});assert.sameValue(Object.getPrototypeOf(o),p);assert.sameValue(o.prototype,false);assert.sameValue(o.x,8);" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.create(0);});assert.throws(TypeError,function(){Object.create({},null);});" = true := by kernel_rfl
example : accepts "function Base(a){this.o=a;} function Other(){} var x=Reflect.construct(Base,[42],Other);assert(x instanceof Other);assert.sameValue(x.o,42); assert.sameValue(x instanceof Base,false);" = true := by kernel_rfl
example : accepts "class Child extends Object {} var o={a:7};var x=new Child(o);var y=Reflect.construct(Object,[o],Child);assert.notSameValue(x,o);assert.notSameValue(x,y);assert.sameValue(y.a,undefined);assert.sameValue(Object.getPrototypeOf(x),Child.prototype);" = true := by kernel_rfl
example : accepts "function Base(){} Base.prototype=3;var d=new Base();assert.sameValue(Reflect.getPrototypeOf(d),Object.prototype);" = true := by kernel_rfl
example : accepts "function Save(){this.args=arguments;}var x=Reflect.construct(Save,[1,2]);assert.sameValue(x.args.length,2);assert.sameValue(x.args[0],1);" = true := by kernel_rfl
example : accepts "var x;function Save(){x=Object.getPrototypeOf(this);}var y=Reflect.construct(Save,[],Array);assert.sameValue(x,Array.prototype);assert.sameValue(Object.getPrototypeOf(y),x);" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Reflect.construct(Object,[],Date.now);});assert.throws(TypeError,function(){Reflect.construct(Symbol,[]);});" = true := by kernel_rfl
example : accepts "var d=new D();assert(d instanceof D);function D(){}" = true := by kernel_rfl
example : accepts "var p=Object.getPrototypeOf(this); assert(p.isPrototypeOf(this));" = true := by kernel_rfl
example : accepts "var x=Reflect.construct(Object,[],Symbol);assert.sameValue(Object.getPrototypeOf(x),Symbol.prototype);assert.throws(TypeError,function(){Reflect.construct(Symbol,[]);});" = true := by kernel_rfl
example : accepts "var x=Reflect.construct(Object,[],BigInt);assert.sameValue(Object.getPrototypeOf(x),BigInt.prototype);assert.throws(TypeError,function(){Reflect.construct(BigInt,[]);});" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "assert.sameValue(Object.getPrototypeOf(0),Object.prototype);" = false := by kernel_rfl
example : accepts "var x={};assert(x.isPrototypeOf(x));" = false := by kernel_rfl
example : accepts "var p={};var o=Object.create(p);assert(o.isPrototypeOf(p));" = false := by kernel_rfl
example : accepts "var x=Object.create(null);assert(x instanceof Object);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.prototype.isPrototypeOf.call(undefined,17n);});" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.getPrototypeOf(false);});" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Reflect.construct(Object,[]);});" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.create(null);});" = false := by kernel_rfl
example : accepts "class Child extends Object {}var o={x:2};var c=new Child(o);assert.sameValue(c,o);" = false := by kernel_rfl
example : accepts "var o={};var c=Reflect.construct(Object,[o],Function);assert.sameValue(c,o);" = false := by kernel_rfl
example : accepts "function SetIt(x){this.o=x;}var c=Reflect.construct(SetIt,[7],Array);assert.sameValue(c.o,8);" = false := by kernel_rfl
example : accepts "var x;function Save(){x=Object.getPrototypeOf(this);}var y=Reflect.construct(Save,[],Array);assert.sameValue(x,Save.prototype);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object.getPrototypeOf(RangeError),Function.prototype);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Reflect.construct(Object,[],Symbol);});" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Reflect.construct(Object,[],BigInt);});" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "class X extends Object{} class X extends Object{} assert.sameValue(Object.getPrototypeOf(X),Object);" = false := by kernel_rfl
example : accepts "function X(a,b){this.o=a;} var y=Reflect.construct(X,[1],,Array); assert(y instanceof Array);" = false := by kernel_rfl
example : accepts "var x=Object.create({__proto__:null,__proto__:null});assert(x instanceof Object);" = false := by kernel_rfl
example : accepts "var x=Object.create({}),;assert(x instanceof Object);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var Object={};assert.sameValue(Object.getPrototypeOf(0),Number.prototype);" = false := by kernel_rfl
example : accepts "var Reflect={};assert.throws(TypeError,function(){Reflect.getPrototypeOf(0);});" = false := by kernel_rfl
example : accepts "function query(){return\n arguments;} var a=query();assert.sameValue(Object.getPrototypeOf(a),Object.prototype);" = false := by kernel_rfl
example : accepts "function query(){return/*\n*/arguments;}var a=query();assert.sameValue(Object.getPrototypeOf(a),Object.prototype);" = false := by kernel_rfl
example : accepts "function X(x,x){this.o=x;}var a=new X(1,2);assert(a instanceof X);" = false := by kernel_rfl
example : accepts "function F(){this.name=1;}var o=new F();assert(o instanceof F);" = false := by kernel_rfl
example : accepts "var x=Object.create(null);assert.sameValue(x.isPrototypeOf(0),false);" = false := by kernel_rfl
example : accepts "var x=Object.create(null);assert.sameValue(Object.getPrototypeOf(x),null);unknown();" = false := by kernel_rfl
example : accepts "var x=Object.create({}, \"abc\");assert(x instanceof Object);" = false := by kernel_rfl
example : accepts "var x=Object.create({}, {x: {get:function(){return 17;}}});assert.sameValue(x.x,17);" = false := by kernel_rfl
example : accepts "var x={get prototype(){throw 1;}};assert.sameValue(Object.getPrototypeOf(x),Object.prototype);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.getPrototypeOf(this);});" = false := by kernel_rfl
example : accepts "assert.sameValue(Object.getPrototypeOf(X),Object);class X extends Object {}" = false := by kernel_rfl
example : accepts "function F(){} F.prototype=this;var o=new F();assert(o instanceof F);" = false := by kernel_rfl
example : accepts "var p={isPrototypeOf:2};var x=Object.create(p);assert(p.isPrototypeOf(x));" = false := by kernel_rfl
example : accepts "var a=Object.create({__proto__:null});assert(a instanceof Object);" = false := by kernel_rfl
example : accepts "var a=Object.create({}, {x:{value:1,value:2}});assert(a instanceof Object);" = false := by kernel_rfl

end Tests
end JsProof.Test262.ObjectLineage
