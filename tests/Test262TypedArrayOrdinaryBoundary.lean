import Test262TypedArrayOrdinary
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayOrdinary.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem double_name : accepted "testWithTypedArrayConstructors(function(C, make) { let C = new C(make(1)); a.foo=2; assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem duplicate : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); var a=Symbol(\"1\"); assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem shadow_symbol : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); var Symbol=Symbol(\"1\"); assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem scope : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a[s]=2;let s=Symbol(\"1\"); assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem global_alias : accepted "let a = Symbol(\"1\"); testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=2; assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem wrong_view : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); b.foo=2; assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem out_of_scope : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=x; assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem extra : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=2; assert.sameValue(a.foo, 2); });alert();" = false := by kernel_rfl

theorem ignored : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=2;  });" = false := by kernel_rfl

theorem unsupported : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.setPrototypeOf(a, null); assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem wrong_throw : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, \"foo\", {set:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.foo=1;}); assert.sameValue(a.foo, undefined); });" = false := by kernel_rfl

theorem line_throw : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, \"foo\", {set:function(){throw\nnew Test262Error();}});assert.throws(Test262Error,function(){a.foo=1;}); assert.sameValue(a.foo, undefined); });" = false := by kernel_rfl

theorem wrong_names : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, \"foo\", {set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){b.foo=1;}); assert.sameValue(a.foo, undefined); });" = false := by kernel_rfl

theorem wrong_detach : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); $DETACHBUFFER(b.buffer); assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem wrong_gate : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); $DETACHBUFFER(a.buffer); assert.sameValue(a.foo, 2); });" = false := by kernel_rfl

theorem wrong_loop : accepted "var ks = [\"1.0\"]; testWithTypedArrayConstructors(function(C){other.forEach(function(k){let a=new C(); assert.sameValue(a[k],undefined); }); });" = false := by kernel_rfl

theorem empty_keys : accepted "var ks = []; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); assert.sameValue(a[k],undefined); }); });" = false := by kernel_rfl

theorem cycle : accepted "var ks = [\"1.0\"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(C){let a=new C(); assert.sameValue(a[k],undefined); }); });" = false := by kernel_rfl

theorem drop : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); delete a.foo; assert.sameValue(a.foo,undefined); });" = false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Boundary

#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.double_name
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.shadow_symbol
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.scope
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.global_alias
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.wrong_view
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.out_of_scope
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.extra
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.ignored
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.unsupported
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.wrong_throw
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.line_throw
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.wrong_names
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.wrong_detach
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.wrong_gate
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.wrong_loop
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.empty_keys
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.cycle
#print axioms JsProof.Test262.TypedArrayOrdinary.Boundary.drop
