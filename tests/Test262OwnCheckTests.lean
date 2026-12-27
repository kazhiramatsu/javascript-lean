import Test262OwnCheck
import Test262Reflexivity

/-!
Synthetic Script regressions. Probe key conversion order, shapes and abrupt side effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.OwnCheck.pass
#print axioms JsProof.Test262.OwnCheck.check_iff
#print axioms JsProof.Test262.OwnCheck.execute_iff
#print axioms JsProof.Test262.OwnCheck.Ran.unique
#print axioms JsProof.Test262.OwnCheck.step_iff
#print axioms JsProof.Test262.OwnCheck.catches_iff
#print axioms JsProof.Test262.OwnCheck.assertValue_iff
#print axioms JsProof.Test262.OwnCheck.Term.eval_iff
#print axioms JsProof.Test262.OwnCheck.plain_iff
#print axioms JsProof.Test262.OwnCheck.Query.run_iff
#print axioms JsProof.Test262.OwnCheck.define_applied
#print axioms JsProof.Test262.OwnCheck.Probe.via_iff
#print axioms JsProof.Test262.OwnCheck.Probe.box_iff
#print axioms JsProof.Test262.OwnCheck.Probe.asKey_iff
#print axioms JsProof.Test262.OwnCheck.Probe.toKey_iff
#print axioms JsProof.Test262.OwnCheck.Probe.inspect_iff
#print axioms JsProof.Test262.OwnCheck.Probe.run_iff
#print axioms JsProof.Test262.OwnCheck.Probe.Checked.unique
#print axioms JsProof.Test262.OwnCheck.Probe.static_rejects_first
#print axioms JsProof.Test262.OwnCheck.Probe.prototype_throws_first
#print axioms JsProof.Test262.OwnCheck.Probe.prototype_rejects_after
#print axioms JsProof.Test262.OwnCheck.Probe.object_result
#print axioms JsProof.Test262.OwnCheck.Probe.never_calls_accessor
#print axioms JsProof.Test262.OwnCheck.Program.run
#print axioms JsProof.Test262.OwnCheck.Program.check
#print axioms JsProof.Test262.OwnCheck.Query.run
#print axioms JsProof.Test262.OwnCheck.Probe.run
#print axioms JsProof.Test262.OwnCheck.ops
#print axioms JsProof.Test262.OwnCheck.call
#print axioms JsProof.Test262.OwnCheck.step
#print axioms JsProof.Test262.OwnCheck.execute
#print axioms JsProof.Test262.OwnCheck.start
#print axioms JsProof.Test262.OwnCheck.define
#print axioms JsProof.Test262.OwnCheck.readFields
#print axioms JsProof.Test262.OwnCheck.Effect.apply
#print axioms JsProof.Test262.OwnCheck.Read.closure
#print axioms JsProof.Test262.OwnCheck.Read.command
#print axioms JsProof.Test262.OwnCheck.Read.member
#print axioms JsProof.Test262.OwnCheck.Read.term
#print axioms JsProof.Test262.OwnCheck.parse
#print axioms JsProof.Test262.OwnCheck.lexAll

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "var base={get f(){throw new Test262Error();}};var c=Object.create(base);assert(!c.hasOwnProperty('f'));assert(!c.propertyIsEnumerable('f'));assert(Object.hasOwn(base,'f'));" = true := by kernel_rfl
example : accepts "var o={set f(x){throw new Test262Error();},get f(){return 4;}};Object.defineProperty(o,'f',{enumerable:false});assert(o.hasOwnProperty('f'));assert(!o.propertyIsEnumerable('f'));" = true := by kernel_rfl
example : accepts "var o={hasOwnProperty:null};assert(Object.hasOwn(o,'hasOwnProperty'));assert(Object.prototype.hasOwnProperty.call(o,'hasOwnProperty'));" = true := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'__proto__',{value:-0});assert(Object.hasOwn(o,'__proto__'));assert.sameValue(o.__proto__,-0);" = true := by kernel_rfl
example : accepts "var k={};var hits=0;k[Symbol.toPrimitive]=function(a){hits++;throw new Test262Error();};assert.throws(TypeError,function(){Object.hasOwn(undefined,k);});assert.sameValue(hits,0);" = true := by kernel_rfl
example : accepts "var k={get toString(){this.hint='read';throw new Test262Error();}};assert.throws(Test262Error,function(){Object.prototype.propertyIsEnumerable.call(null,k);});assert.sameValue(k.hint,'read');" = true := by kernel_rfl
example : accepts "var k={};k[Symbol.toPrimitive]=function(a){this.hint=a;return 'x';};assert.throws(TypeError,function(){Object.prototype.hasOwnProperty.call(null,k);});assert.sameValue(k.hint,'string');" = true := by kernel_rfl
example : accepts "var k={};k[Symbol.toPrimitive]=function(){return k;};var o={};assert.throws(TypeError,function(){Object.hasOwn(o,k);});" = true := by kernel_rfl
example : accepts "var o={toString:function(){this.hint=2;return 'hint';}};assert(Object.hasOwn(o,o));assert.sameValue(o.hint,2);" = true := by kernel_rfl
example : accepts "var o={get __proto__(){throw new Test262Error();}};assert(Object.hasOwn(o,'__proto__'));" = true := by kernel_rfl
example : accepts "var k={toString:function(){return k;},valueOf:function(){return 'a';}};var o={a:null};assert(o.propertyIsEnumerable(k));" = true := by kernel_rfl
example : accepts "var o={};var a=Symbol();var b=Symbol();o[a]=false;assert(Object.hasOwn(o,a));assert(!o.hasOwnProperty(b));" = true := by kernel_rfl
example : accepts "var o={a:0,set a(val){;},get a(){return 42;},a:NaN};assert(o.hasOwnProperty('a'));assert.sameValue(o.a,NaN);" = true := by kernel_rfl
example : accepts "assert.sameValue(Object.hasOwn.length,2);assert.sameValue(Object.prototype.propertyIsEnumerable.prototype,undefined);assert(Object.hasOwn(Object.prototype,'hasOwnProperty'));" = true := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'a',{get:undefined});assert(o.hasOwnProperty('a'));assert(!o.propertyIsEnumerable('a'));" = true := by kernel_rfl
example : accepts "var o={f:4};var sym=Symbol();var k={};k[Symbol.toPrimitive]=function(h){return h;};assert.sameValue(Object.hasOwn(o,k),false);" = true := by kernel_rfl
example : accepts "var o={x:4};var k={};k[Symbol.toPrimitive]=null;Object.defineProperty(k,'toString',{value:function(){return 'x';}});assert(Object.hasOwn(o,k));" = true := by kernel_rfl
example : accepts "var o={};var bad={};bad[Symbol.toPrimitive]=false;assert.throws(TypeError,function(){Object.hasOwn(o,bad);});" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var k={};k[Symbol.toPrimitive]=function(h){this.hint=h;throw new Test262Error();};assert.throws(TypeError,function(){Object.prototype.hasOwnProperty.call(null,k);});" = false := by kernel_rfl
example : accepts "var k={get toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){Object.hasOwn(null,k);});" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'x',{value:4});assert(o.propertyIsEnumerable('x'));" = false := by kernel_rfl
example : accepts "var base={x:true};var o=Object.create(base);assert(o.hasOwnProperty('x'));" = false := by kernel_rfl
example : accepts "var o={get x(){throw new Test262Error();}};assert.throws(Test262Error,function(){Object.hasOwn(o,'x');});" = false := by kernel_rfl
example : accepts "var count=0;var k={toString:function(){count++;return 'name';}};assert.throws(TypeError,function(){Object.hasOwn(null,k);});assert.sameValue(count,1);" = false := by kernel_rfl
example : accepts "var o={a:-0};assert.sameValue(o.a,0);" = false := by kernel_rfl
example : accepts "var o={};assert(Object.hasOwn(o,'foo'));" = false := by kernel_rfl
example : accepts "var o={};var a=Symbol();var b=Symbol();o[a]=0;assert(Object.hasOwn(o,b));" = false := by kernel_rfl
example : accepts "var o={};var k={};k[Symbol.toPrimitive]=function(){return k;};assert.throws(Test262Error,function(){Object.hasOwn(o,k);});" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var o={get f(x){return 0;}};assert(o.hasOwnProperty('f'));" = false := by kernel_rfl
example : accepts "var o={set f(){}};assert(o.hasOwnProperty('f'));" = false := by kernel_rfl
example : accepts "var o={get f(){throw/*\n*/new Test262Error();}};assert(o.hasOwnProperty('f'));" = false := by kernel_rfl
example : accepts "var o={f:1};assert(Object.hasOwn(o,'f');" = false := by kernel_rfl
example : accepts "var n=0;var k={toString:function(){n/*\n*/++;return 'f';}};var o={f:1};assert(o.hasOwnProperty(k));" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var o={__proto__:null};assert(!Object.hasOwn(o,'__proto__'));" = false := by kernel_rfl
example : accepts "var o={hasOwnProperty:function(){return true;}};assert(o.hasOwnProperty('x'));" = false := by kernel_rfl
example : accepts "var Object={};assert(Object.hasOwn(Object,'hasOwn'));" = false := by kernel_rfl
example : accepts "var o={x:1};assert(Object.hasOwn(o,'x'));garbage();" = false := by kernel_rfl
example : accepts "var k={toString:function(){return/*\n*/'x';}};var o={x:1};assert(o.hasOwnProperty(k));" = false := by kernel_rfl
example : accepts "var o={};assert(Object.hasOwn(o,'[object Object]'));assert(o.hasOwnProperty({}));" = false := by kernel_rfl
example : accepts "assert(Object.hasOwn(Object,'name'));" = false := by kernel_rfl
example : accepts "var k={};var n=0;k[Symbol.toPrimitive]=function(n){n++;return 'x';};var o={x:1};assert(o.hasOwnProperty(k));" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'x',{get:1});assert(o.hasOwnProperty('x'));" = false := by kernel_rfl
example : accepts "var o={};var o={};assert(!Object.hasOwn(o,'x'));" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'x',{enumerable:true,enumerable:false});assert(o.hasOwnProperty('x'));" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'a',{value:1,get:undefined});assert(o.hasOwnProperty('a'));" = false := by kernel_rfl
example : accepts "var o={};assert(!o.hasOwnProperty('foo'))" = false := by kernel_rfl
example : accepts "var o={x:1};" = false := by kernel_rfl

end Tests
end JsProof.Test262.OwnCheck
