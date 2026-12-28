import Test262RegExpLiteral
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLiteral.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem array_optional : checked r#"var sourceText="x"; var got=/(x)?x/.exec(sourceText); var wanted=["x",undefined]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem array_fold : checked r#"var sourceText="3Ping2"; var got=/([a-z]+)/ig.exec(sourceText); var wanted=["Ping","Ping"]; wanted.index=1; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem array_divert : checked r#"var sourceText="dz"; var got=/a(y)|d(z)/.exec(sourceText); var wanted=["dz",undefined,"z"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

theorem array_backtrack : checked r#"var sourceText="abc"; var got=/^([a-z]+)*[a-z]$/.exec(sourceText); var wanted=["abc","ab"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLiteral.Controls

#print axioms JsProof.Test262.RegExpLiteral.Controls.array_optional
#print axioms JsProof.Test262.RegExpLiteral.Controls.array_fold
#print axioms JsProof.Test262.RegExpLiteral.Controls.array_divert
#print axioms JsProof.Test262.RegExpLiteral.Controls.array_backtrack
