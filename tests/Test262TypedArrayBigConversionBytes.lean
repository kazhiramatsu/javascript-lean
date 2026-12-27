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

theorem bytes_decimal : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='9007199254740993';assert.sameValue(a[0],9007199254740993n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem bytes_rounded : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='9007199254740993';assert.sameValue(a[0],9007199254740992n);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem bytes_reduce : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='18446744073709551617';assert.sameValue(a[0],1n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem bytes_sign : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[1]='-18446744073709551615';assert.sameValue(a[1],1n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem bytes_diverge : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='-1';assert.sameValue(a[0],-1n);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem bytes_diverge_reverse : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='0xffffffffffffffff';assert.sameValue(a[0],18446744073709551615n);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem bytes_large : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='0x1000000000000000000000000000000000000002';assert.sameValue(a[0],2n);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem bytes_binary : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='0B101';a[1]='0o41';assert.sameValue(a[0],5n);assert.sameValue(a[1],33n);},null,null,["immutable"]);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayBigConversion.Controls

#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_decimal
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_rounded
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_reduce
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_sign
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_diverge
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_diverge_reverse
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_large
#print axioms JsProof.Test262.TypedArrayBigConversion.Controls.bytes_binary
