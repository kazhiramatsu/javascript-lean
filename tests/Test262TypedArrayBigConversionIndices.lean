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

theorem indices_missing : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(SyntaxError,function(){a[2]='1.2';});assert.sameValue(a[2],undefined);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_string : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);assert.throws(SyntaxError,function(){a['-0']='0x';});assert.sameValue(a[0],7n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_minus : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[-0]='33';assert.sameValue(a[0],33n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_zero : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a['-0']='3';assert.sameValue(a[0],0n);assert.sameValue(a['-0'],undefined);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_negative : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[-1]='3';assert.sameValue(a[-1],3n);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem indices_own : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[1]='3';assert.sameValue(Reflect.has(a,"1"),true);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_later : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);assert.throws(SyntaxError,function(){a[0]='3e0';});a[1]='27';assert.sameValue(a[0],7n);assert.sameValue(a[1],27n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_empty : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(0));assert.throws(SyntaxError,function(){a[0]='0o8';});assert.sameValue(a[0],undefined);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_init : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make([5n,7n]));a[1]='0x1';assert.sameValue(a[0],5n);assert.sameValue(a[1],1n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem indices_read : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make([5n,7n]));a[1]='0x1';assert.sameValue(a[0],1n);},null,null,["immutable"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayBigConversion.Controls

#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_missing
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_string
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_minus
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_zero
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_negative
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_own
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_later
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_empty
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_init
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.indices_read
