import Test262RegExpFoldMatrix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldMatrix.Boundary

private def admitted (s : String) : Bool := (RegExpFoldMatrix.candidate s).isSome

theorem excluded_update : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.test("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x0041, 0x0061); // wrong method
"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "u");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x0041, 0x0061); // case sensitive
"# = false := by kernel_rfl
theorem excluded_lower : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x004b, 0x006b); // lower case syntax
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x0041, 0x0061); // ordinary
print(3);
"# = false := by kernel_rfl
theorem excluded_break_line : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x0041, 0x0061); // actual print(3)
"# = false := by kernel_rfl
theorem excluded_comment : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x0041, 0x0061); print(3); // bad
"# = false := by kernel_rfl
theorem excluded_short : admitted r#"function test(code, ...equivs) {
  var codeRe = new RegExp(String.fromCodePoint(code) + "+", "iu");
  var ans = String.fromCodePoint(code) + equivs.map(c => String.fromCodePoint(c)).join("");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
  codeRe = new RegExp("[" + String.fromCodePoint(code) + "]+", "iu");
  assert.compareArray(codeRe.exec("<" + ans + ">"), [ans]);
}
test(0x41, 0x61); // spelling
"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_update
#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_lower
#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_break_line
#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpFoldMatrix.Boundary.excluded_short

end JsProof.Test262.RegExpFoldMatrix.Boundary
