import Test262BigIntConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem builder_zero : checked r#"let a='123';for(let i=0;i<0;i++)a+='0';assert.sameValue(BigInt(a),123n);"# = some true := by kernel_rfl

theorem builder_count : checked r#"let s='0B1';for(let i=0;i<65;i++)s+='0';assert.sameValue(BigInt(s),36893488147419103232n);"# = some true := by kernel_rfl

theorem builder_reset : checked r#"let s='0B1';for(let i=0;i<65;i++)s+='0';assert.sameValue(BigInt(s),36893488147419103232n);s='-00';for(let k=0;k<3;k++)s+='12';assert.sameValue(BigInt(s),-121212n);"# = some true := by kernel_rfl

theorem builder_power : checked r#"let s='0B1';for(let i=0;i<65;i++)s+='0';assert.sameValue(BigInt(s),18446744073709551616n);"# = some false := by kernel_rfl

theorem builder_space : checked r#"let a='1';for(let i=0;i<2;i++)a+=' 1';assert.throws(SyntaxError,function(){BigInt(a);});"# = some true := by kernel_rfl

theorem builder_reset_wrong : checked r#"let s='0B1';for(let i=0;i<65;i++)s+='0';s='-00';for(let k=0;k<3;k++)s+='12';assert.sameValue(BigInt(s),121212n);"# = some false := by kernel_rfl

end JsProof.Test262.BigIntConversion.Controls

#print axioms JsProof.Test262.BigIntConversion.Controls.builder_zero
#print axioms JsProof.Test262.BigIntConversion.Controls.builder_count
#print axioms JsProof.Test262.BigIntConversion.Controls.builder_reset
#print axioms JsProof.Test262.BigIntConversion.Controls.builder_power
#print axioms JsProof.Test262.BigIntConversion.Controls.builder_space
#print axioms JsProof.Test262.BigIntConversion.Controls.builder_reset_wrong
