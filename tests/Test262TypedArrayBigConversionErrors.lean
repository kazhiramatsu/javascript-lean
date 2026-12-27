import Test262TypedArrayBigConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayBigConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_newline : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(SyntaxError,function(){a[0]='1 2';});assert.sameValue(a[0],0n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_type : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);assert.throws(TypeError,function(){a[0]=1;});assert.sameValue(a[0],7n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_value : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);assert.throws(SyntaxError,function(){a[0]='3e0';});assert.sameValue(a[0],0n);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem errors_fraction : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='1';assert.sameValue(a[0],1n);assert.throws(TypeError,function(){a[0]=-.1;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_pow : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(TypeError,function(){a[0]=Math.pow(2,63);});assert.sameValue(a[0],0n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_power_range : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(SyntaxError,function(){a[0]=Math.pow(123,4);});},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem errors_symbol : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='1';assert.sameValue(a[0],1n);assert.throws(TypeError,function(){a[0]=Symbol();});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_bool : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='1';assert.sameValue(a[0],1n);a[0]=false;assert.sameValue(a[0],0n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_nan : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='1';assert.sameValue(a[0],1n);assert.throws(TypeError,function(){a[0]=NaN;});assert.throws(SyntaxError,function(){a[0]='NaN';});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem errors_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(TypeError,function(){a[0]='1n';});},null,null,["immutable"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayBigConversion.Controls

#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_newline
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_type
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_value
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_fraction
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_pow
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_power_range
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_symbol
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_bool
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_nan
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.errors_wrong
