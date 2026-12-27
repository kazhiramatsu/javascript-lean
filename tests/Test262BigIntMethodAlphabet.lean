import Test262BigIntMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem alphabet_every : checked r#"for(let r=11;r<=36;r++){for(let i=10n;i<r;i++){assert.sameValue(i.toString(r),String.fromCharCode(Number(i+87n)));}}"# = some true := by kernel_rfl

theorem alphabet_shifted : checked r#"for(let r=11;r<=36;r++){for(let i=10n;i<r;i++){assert.sameValue(i.toString(r),String.fromCharCode(Number(i+86n)));}}"# = some false := by kernel_rfl

theorem alphabet_late : checked r#"for(let r=35;r<=36;r++){for(let i=34n;i<r;i++){assert.sameValue(i.toString(r),String.fromCharCode(Number(i+87n)));}}"# = some true := by kernel_rfl

theorem alphabet_false_end : checked r#"for(let r=35;r<=36;r++){for(let i=34n;i<r;i++){assert.sameValue(i.toString(r),String.fromCharCode(Number(i+88n)));}}"# = some false := by kernel_rfl

end JsProof.Test262.BigIntMethod.Controls

#print axioms JsProof.Test262.BigIntMethod.Controls.alphabet_every
#print axioms JsProof.Test262.BigIntMethod.Controls.alphabet_shifted
#print axioms JsProof.Test262.BigIntMethod.Controls.alphabet_late
#print axioms JsProof.Test262.BigIntMethod.Controls.alphabet_false_end
