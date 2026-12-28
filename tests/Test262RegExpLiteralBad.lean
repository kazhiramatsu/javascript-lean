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

theorem bad_match : checked r#"var z=/xyz/.test("xyz"); assert(!z);"# = some false := by kernel_rfl

theorem bad_slot : checked r#"assert.sameValue(/(X)?x/.exec("xx")[1],"x");"# = some false := by kernel_rfl

theorem bad_name : checked r#"var sourceText="one"; var got=/x/.exec("x"); var wanted=["x"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some false := by kernel_rfl

theorem bad_entry : checked r#"var sourceText="x"; var got=/(x)?x/.exec(sourceText); var wanted=["x",""]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some false := by kernel_rfl

theorem bad_order : checked r#"var sourceText="abc"; var got=/ab|abc/.exec(sourceText); var wanted=["abc"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLiteral.Controls

#print axioms JsProof.Test262.RegExpLiteral.Controls.bad_match
#print axioms JsProof.Test262.RegExpLiteral.Controls.bad_slot
#print axioms JsProof.Test262.RegExpLiteral.Controls.bad_name
#print axioms JsProof.Test262.RegExpLiteral.Controls.bad_entry
#print axioms JsProof.Test262.RegExpLiteral.Controls.bad_order
