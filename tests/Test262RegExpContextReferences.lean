import Test262RegExpContext
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpContext.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem references_unset : checked r#"var sourceText="rk"; var got=/(\2r)(k)/.exec(sourceText); var wanted=["rk","r","k"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem references_repeat : checked r#"var sourceText="-xyxy"; var got=/(xy)+\1/.exec(sourceText); var wanted=["xyxy","xy"]; wanted.index=1; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem references_negative : checked r#"var sourceText="x"; var got=/(?!x(a))x\1/.exec(sourceText); var wanted=["x",undefined]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem references_atomic : checked r#"var sourceText="xxxxzxx"; var got=/(?=(x+))x*z\1/.exec(sourceText); var wanted=["xxzxx","xx"]; wanted.index=2; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem references_partial : checked r#"assert(!/(ab)\1/.test("aba"));"# = some true := by kernel_rfl

theorem references_case : checked r#"assert(/(A)\1/i.test("Aa"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpContext.Controls

#print axioms JsProof.Test262.RegExpContext.Controls.references_unset
#print axioms JsProof.Test262.RegExpContext.Controls.references_repeat
#print axioms JsProof.Test262.RegExpContext.Controls.references_negative
#print axioms JsProof.Test262.RegExpContext.Controls.references_atomic
#print axioms JsProof.Test262.RegExpContext.Controls.references_partial
#print axioms JsProof.Test262.RegExpContext.Controls.references_case
