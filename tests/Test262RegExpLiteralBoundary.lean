import Test262RegExpLiteral
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLiteral.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_subject : accepted "var sourceText=\"xx\"; var got=/(x)?x/.exec(other); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}" = false := by kernel_rfl

theorem excluded_wrong_expectation : accepted "var sourceText=\"xx\"; var got=/(x)?x/.exec(sourceText); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=other; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}" = false := by kernel_rfl

theorem excluded_loop_shadow : accepted "var sourceText=\"xx\"; var got=/(x)?x/.exec(sourceText); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var got=0;got<wanted.length;got++){assert.sameValue(got[got],wanted[got]);}" = false := by kernel_rfl

theorem excluded_output_shadow : accepted "var sourceText=\"xx\"; var sourceText=/(x)?x/.exec(sourceText); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}" = false := by kernel_rfl

theorem excluded_global_shadow : accepted "var Math=\"xx\"; var got=/(x)?x/.exec(Math); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=Math; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}" = false := by kernel_rfl

theorem excluded_operator : accepted "var sourceText=\"xx\"; var got=/(x)?x/.exec(sourceText); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j\n++){assert.sameValue(got[j],wanted[j]);}" = false := by kernel_rfl

theorem excluded_exec_wrong : accepted "var sourceText=\"xx\"; var got=/(x)?x/.run(sourceText); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);}" = false := by kernel_rfl

theorem excluded_setter : accepted "var sourceText=\"xx\"; var got=/(x)?x/.exec(sourceText); var wanted=[\"xx\",\"x\"]; wanted.index=0; wanted.input=sourceText; assert.sameValue(got.length,wanted.length); assert.sameValue(got.index,wanted.index); assert.sameValue(got.input,wanted.input); for(var j=0;j<wanted.length;j++){assert.sameValue(got[j],wanted[j]);} got.changed = true;" = false := by kernel_rfl

theorem excluded_no_assert : accepted "var x = /q/.exec(\"qq\");" = false := by kernel_rfl

theorem excluded_lookahead : accepted "assert(/(?=a)/.test(\"a\"));" = false := by kernel_rfl

end JsProof.Test262.RegExpLiteral.Boundary

#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_wrong_subject
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_wrong_expectation
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_loop_shadow
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_output_shadow
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_global_shadow
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_operator
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_exec_wrong
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_no_assert
#print axioms JsProof.Test262.RegExpLiteral.Boundary.excluded_lookahead
