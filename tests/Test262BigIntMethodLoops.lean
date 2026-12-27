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

theorem loops_all : checked r#"for(let r=2;r<=36;r++){assert.sameValue((0n).toString(r),"0","0 radix"+r);assert.sameValue((-1n).toString(r),"-1");}"# = some true := by kernel_rfl

theorem loops_bad_base : checked r#"for(let r of [0,1,37,null]){assert.throws(RangeError,function(){(0n).toString(r);},""+r);}"# = some true := by kernel_rfl

theorem loops_wrong_end : checked r#"for(let r=2;r<=3;r++){assert.sameValue((2n).toString(r),"10");}"# = some false := by kernel_rfl

theorem loops_bad_missing : checked r#"for(let r of [0,1,37,36]){assert.throws(RangeError,function(){(0n).toString(r);});}"# = some false := by kernel_rfl

end JsProof.Test262.BigIntMethod.Controls

#print axioms JsProof.Test262.BigIntMethod.Controls.loops_all
#print axioms JsProof.Test262.BigIntMethod.Controls.loops_bad_base
#print axioms JsProof.Test262.BigIntMethod.Controls.loops_wrong_end
#print axioms JsProof.Test262.BigIntMethod.Controls.loops_bad_missing
