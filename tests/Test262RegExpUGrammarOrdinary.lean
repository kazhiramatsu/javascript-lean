import Test262RegExpUGrammar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUGrammar.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpUGrammar.lexAll s | none
  let c ← RegExpUGrammar.parse ts
  return RegExpUGrammar.check c

theorem control : checked r#"assert.throws(SyntaxError, () => eval(`/[\\c6]/u`));
assert.compareArray(/[\cK]/u.exec("\u000b"), ["\u000b"]);"# = some true := by kernel_rfl
theorem zero : checked r#"assert.compareArray(/\0D/u.exec("\0D"), ["\0D"]);
assert.throws(SyntaxError, () => eval(`/\\078/u`));
assert.throws(SyntaxError, () => eval(`/[\\013]/u`));"# = some true := by kernel_rfl
theorem in_class : checked r#"assert.throws(SyntaxError, () => eval(`/\\-/u`));
assert.compareArray(/[x\-q]+/u.exec("-x"), ["-x"]);"# = some true := by kernel_rfl
theorem ahead : checked r#"assert.compareArray(/.D(?=F)/u.exec("xxIDF"), ["ID"]);
assert.throws(SyntaxError, () => eval(`/xy(?!Z)*/u`));"# = some true := by kernel_rfl
theorem captures : checked r#"assert.throws(SyntaxError, () => eval(`/\\12/u`));
assert.compareArray(/(K.)(Y.)\2/u.exec("K7Y3Y3"), ["K7Y3Y3", "K7", "Y3"]);"# = some true := by kernel_rfl
theorem punctuation : checked r#"assert.throws(SyntaxError, () => eval(`/{12,24}/u`));
assert.throws(SyntaxError, () => eval(`/]/u`));
assert.throws(SyntaxError, () => eval(`/\\xCZ/u`));
assert.throws(SyntaxError, () => eval(`/[\\u0037\\Q000A]/u`));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpUGrammar.Ordinary.control
#print axioms JsProof.Test262.RegExpUGrammar.Ordinary.zero
#print axioms JsProof.Test262.RegExpUGrammar.Ordinary.in_class
#print axioms JsProof.Test262.RegExpUGrammar.Ordinary.ahead
#print axioms JsProof.Test262.RegExpUGrammar.Ordinary.captures
#print axioms JsProof.Test262.RegExpUGrammar.Ordinary.punctuation

end JsProof.Test262.RegExpUGrammar.Ordinary
