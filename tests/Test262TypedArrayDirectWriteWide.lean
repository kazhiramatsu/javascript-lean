import Test262TypedArrayDirectWrite
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayDirectWrite.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wide_wrap : checked r#"const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[1];assert.sameValue(dst[0],5n);dst[0]=data[0];assert.sameValue(dst[0],-1n);"# = some true := by kernel_rfl

theorem wide_unsigned : checked r#"const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigUint64Array(1);dst[0]=data[0];assert.sameValue(dst[0],18446744073709551615n);"# = some true := by kernel_rfl

theorem wide_signed : checked r#"const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[2];assert.sameValue(dst[0],-9223372036854775808n);"# = some true := by kernel_rfl

theorem wide_stale : checked r#"const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[1];assert.sameValue(dst[0],5n);dst[0]=data[0];assert.sameValue(dst[0],5n);"# = some false := by kernel_rfl

theorem wide_magnitude : checked r#"const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigUint64Array(1);dst[0]=data[1];assert.sameValue(dst[0],18446744073709551621n);"# = some false := by kernel_rfl

theorem wide_sign : checked r#"const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[2];assert.sameValue(dst[0],9223372036854775808n);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayDirectWrite.Controls

#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.wide_wrap
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.wide_unsigned
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.wide_signed
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.wide_stale
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.wide_magnitude
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.wide_sign
