import Test262TypedArrayOrdinary
import Test262Reflexivity

/-! These parsed programs lie beyond the scope of the ordinary
projection. Rejection does not assert that the source is false. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayOrdinary.ScopeTests

private def excluded (source : String) : Bool :=
  match lexAll source with
  | .ok ts =>
    match parse ts with
    | some p => !check p
    | none => false
  | .error _ => false

theorem excludes_zero : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a["-0"], undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_index : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a[0],0);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_fraction : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a["1.5"],undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_nan : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a.NaN,undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_negative : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a[-1],undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_exponent : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a["1e+21"],undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_small : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a["0.000001"],undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_prototype : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(Reflect.has(a,"subarray"),true);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_length : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(a.length,1);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_constructor : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(Reflect.has(a,"constructor"),true);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_legacy : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(Reflect.has(a,"__proto__"),true);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_getter : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);assert.sameValue(Reflect.has(a,"__lookupGetter__"),true);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_restoration : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);TypedArray.prototype.foo=1;assert.sameValue(a.foo,1);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_delete_failure : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);Object.defineProperty(a,"x",{value:1});assert.sameValue(delete a.x,false);}, null, ["passthrough"]);"# = true := by kernel_rfl

theorem excludes_host_twice : excluded r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);$DETACHBUFFER(a.buffer);assert.sameValue(a.x,undefined);}, null, ["passthrough"]);"# = true := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.ScopeTests

#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_zero
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_index
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_fraction
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_nan
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_negative
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_exponent
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_small
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_prototype
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_length
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_constructor
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_legacy
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_getter
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_restoration
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_delete_failure
#print axioms JsProof.Test262.TypedArrayOrdinary.ScopeTests.excludes_host_twice
