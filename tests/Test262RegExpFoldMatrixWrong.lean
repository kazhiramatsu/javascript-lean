import Test262RegExpFoldMatrix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldMatrix.Wrong

private def checked (s : String) : Option Bool := RegExpFoldMatrix.candidate s

theorem split : checked r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x0041, 0x0062); // distinct letters
"# = some false := by kernel_rfl
theorem nonexpanding : checked r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x00DF, 0x0053, 0x0053); // no full folding
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldMatrix.Wrong.split
#print axioms JsProof.Test262.RegExpFoldMatrix.Wrong.nonexpanding

end JsProof.Test262.RegExpFoldMatrix.Wrong
