import Test262ObjectBoxEffects
import Test262Reflexivity

/-!
Synthetic Script regressions. Check primitive slots, SameValue, identity, array aliasing, type errors, strict lexical boundaries and declaration order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Boxing.run
#print axioms JsProof.Objects.Boxing.run_iff
#print axioms JsProof.Objects.Boxing.Executes.unique
#print axioms JsProof.Objects.Boxing.call_construct
#print axioms JsProof.Objects.Boxing.direct_object
#print axioms JsProof.Objects.Boxing.distinct_target
#print axioms JsProof.Objects.Boxing.nullish
#print axioms JsProof.Objects.Boxing.allocated_new
#print axioms JsProof.Objects.Boxing.wrapper_exists
#print axioms JsProof.Objects.Boxing.requests_box
#print axioms JsProof.Objects.Boxing.wrapped
#print axioms JsProof.Objects.Boxing.fresh_twice
#print axioms JsProof.Objects.Boxing.wrapped_distinct
#print axioms JsProof.Objects.Boxing.error_iff
#print axioms JsProof.Test262.ObjectBox.lexAll
#print axioms JsProof.Test262.ObjectBox.Scanner.markers
#print axioms JsProof.Test262.ObjectBox.parse
#print axioms JsProof.Test262.ObjectBox.Program.interesting
#print axioms JsProof.Test262.ObjectBox.Program.run
#print axioms JsProof.Test262.ObjectBox.Program.check
#print axioms JsProof.Test262.ObjectBox.convert_iff
#print axioms JsProof.Test262.ObjectBox.apply_iff
#print axioms JsProof.Test262.ObjectBox.evaluate_iff
#print axioms JsProof.Test262.ObjectBox.Evaluates.deterministic
#print axioms JsProof.Test262.ObjectBox.step_iff
#print axioms JsProof.Test262.ObjectBox.instantiate_iff
#print axioms JsProof.Test262.ObjectBox.execute_iff
#print axioms JsProof.Test262.ObjectBox.run_iff
#print axioms JsProof.Test262.ObjectBox.check_iff
#print axioms JsProof.Test262.ObjectBox.Prepared.unique
#print axioms JsProof.Test262.ObjectBox.Ran.unique
#print axioms JsProof.Test262.ObjectBox.Ran.focus
#print axioms JsProof.Test262.ObjectBox.pass
#print axioms JsProof.Test262.ObjectBox.Pass.calls
#print axioms JsProof.Test262.ObjectBox.Applied.blank
#print axioms JsProof.Test262.ObjectBox.Applied.stored
#print axioms JsProof.Test262.ObjectBox.Applied.alias
#print axioms JsProof.Test262.ObjectBox.converted_domain
#print axioms JsProof.Test262.ObjectBox.Converted.failed
#print axioms JsProof.Test262.ObjectBox.Step.caught
#print axioms JsProof.Test262.ObjectBox.changed
#print axioms JsProof.Test262.ObjectBox.Step.alias_write
#print axioms JsProof.Test262.ObjectBox.sum_rounded
#print axioms JsProof.Test262.ObjectBox.product_rounded

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "var a = Object(); var b = new Object(null); assert.notSameValue(a,b); assert.sameValue(a.constructor,Object); assert.sameValue(b.valueOf(),b);" = true := by kernel_rfl
example : accepts "var r = new Object(-0); assert.sameValue(r.valueOf(),-0); assert(r == 0); assert.notSameValue(r.valueOf(),0);" = true := by kernel_rfl
example : accepts "var z = Object(NaN); assert.sameValue(z.valueOf(),NaN); assert(!(z == NaN));" = true := by kernel_rfl
example : accepts "var x = 4n; var a=Object(x); assert(a instanceof BigInt); assert.sameValue(a.valueOf(),x);" = true := by kernel_rfl
example : accepts "var x = Symbol(\"a\"); var y=Symbol(\"a\"); assert.notSameValue(x,y); assert.sameValue(Object(x).valueOf(),x);" = true := by kernel_rfl
example : accepts "var x = \"😀\"; var y=Object(x); assert.sameValue(y.length,2); assert.sameValue(y[1],\"\\uDE00\");" = true := by kernel_rfl
example : accepts "var x = Object(1.2345); assert.sameValue(x.valueOf(),1.2345);" = true := by kernel_rfl
example : accepts "var a=[1]; var b=Object(a); a.push(2); assert.sameValue(a,b); assert.sameValue(b.length,2); assert.sameValue(b[1],2);" = true := by kernel_rfl
example : accepts "var f=Object(g); assert.sameValue(f(),42); function g(){return 42;}" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof f, \"undefined\"); var g=Object(function f(){return 1;}); assert.sameValue(g(),1); assert.sameValue(typeof f, \"undefined\");" = true := by kernel_rfl
example : accepts "var o=new Object(x); assert.sameValue(o.constructor,Object); var x;" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){ Object.prototype.valueOf.call(null); });" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){ (1,Object.prototype.valueOf)(); });" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){ const valueOf=Object.prototype.valueOf; valueOf(); });" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Object.prototype.valueOf.call(false),\"object\");" = true := by kernel_rfl
example : accepts "assert.sameValue(Object((null,2,3),4,5).valueOf(),3);" = true := by kernel_rfl
example : accepts "assert.sameValue(false && Object.prototype.valueOf.call(null),false);" = true := by kernel_rfl
example : accepts "assert.sameValue(Object(0.1 + 0.2).valueOf(),0.30000000000000004);" = true := by kernel_rfl
example : accepts "var obj=Object(-0 * 1); assert.sameValue(obj.valueOf(),-0);" = true := by kernel_rfl
example : accepts "var wrapped = new Object; assert.sameValue(wrapped.toLocaleString(), \"[object Object]\");" = true := by kernel_rfl
example : accepts "assert.sameValue(Object((-1).toString()).valueOf(),\"-1\");" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var x=Object(false); assert.sameValue(x,false);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(),Object());" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(-0).valueOf(),0);" = false := by kernel_rfl
example : accepts "assert(Object(NaN) == NaN);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(1.2345).valueOf(),1.2346);" = false := by kernel_rfl
example : accepts "var a=[]; var b=Object(a); a.push(3); assert.sameValue(b.length,0);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.prototype.valueOf.call(false);});" = false := by kernel_rfl
example : accepts "assert.sameValue(Object((1,2),3).valueOf(),1);" = false := by kernel_rfl
example : accepts "var obj = new Object(1); assert(obj);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(-1 .toString()).valueOf(),\"-1\");" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(-Infinity.toString()).valueOf(),\"-Infinity\");" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "assert.sameValue(Object((1,2,)).valueOf(),2);" = false := by kernel_rfl
example : accepts "var r=Object(1); assert(r = = 1);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(01n).valueOf(),1n);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(1.5n).valueOf(),1n);" = false := by kernel_rfl
example : accepts "var r=Object(0); assert(r=== =0);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var Object = function(){return 3;}; assert.sameValue(Object(),3);" = false := by kernel_rfl
example : accepts "var f = Object(function(){return\n3;}); assert.sameValue(f(),undefined);" = false := by kernel_rfl
example : accepts "function g(){return/*\n*/3;} var f = Object(g); assert.sameValue(f(),undefined);" = false := by kernel_rfl
example : accepts "var x=Object({valueOf:4}); assert.sameValue(x.valueOf(),x);" = false := by kernel_rfl
example : accepts "var Null = Object({__proto__:null}); assert.sameValue(Null.constructor,undefined);" = false := by kernel_rfl
example : accepts "var s = Object(1); assert(s == \"1\");" = false := by kernel_rfl
example : accepts "var a=Object(1);var a=Object(2);assert.sameValue(a.valueOf(),2);" = false := by kernel_rfl
example : accepts "var o=Object({}); o.x=2; assert.sameValue(o.x,2);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(1e3).valueOf(),1000);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(1).valueOf(),1); other();" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof unknown, \"undefined\");" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){const Object = Object.prototype.valueOf; Object();});" = false := by kernel_rfl
example : accepts "assert.sameValue(Object(void 0 .toString()).constructor,Object);" = false := by kernel_rfl

end Tests
end JsProof.Test262.ObjectBox
