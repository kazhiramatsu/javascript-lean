import Test262RegExpFoldMatrix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldMatrix.Ordinary

private def checked (s : String) : Option Bool := RegExpFoldMatrix.candidate s

theorem supplement : checked r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x10402, 0x1042A, 0x10402); // supplementary repeated
"# = some true := by kernel_rfl
theorem greedy : checked r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x03C3, 0x03A3, 0x03C2); // all sigma variants
test(0x017F, 0x0053); // second call
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldMatrix.Ordinary.supplement
#print axioms JsProof.Test262.RegExpFoldMatrix.Ordinary.greedy

end JsProof.Test262.RegExpFoldMatrix.Ordinary
