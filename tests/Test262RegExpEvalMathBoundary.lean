import Test262RegExpEvalMath
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEvalMath.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpEvalMath.lexAll s | return false
  return (RegExpEvalMath.parse ts).isSome

theorem excluded_other_receiver : admitted r#"var __re = new RegExp(JSON, eval("'gi'"));
assert.sameValue(__re.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var __re = new RegExp(Math, eval("'gi'"));
assert.sameValue(other.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"var __re = new RegExp(Math, (0,eval)("'gi'"));
assert.sameValue(__re.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"__re = new RegExp(Math, eval("'gi'"));
assert.sameValue(__re.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");"# = false := by kernel_rfl
theorem excluded_wildcard : admitted r#"var __re = new RegExp(Math, eval("'gi'"));
assert.sameValue(__re.arbitrary, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");"# = false := by kernel_rfl
theorem excluded_zeroes : admitted r#"var __re = new RegExp(Math, eval("'gi'"));
assert.sameValue(__re.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 00);
assert.notSameValue(typeof __re.source, "symbol");"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"var __re = new RegExp(Math, eval("'gi'"));
assert.sameValue(__re.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");__re.test('x');"# = false := by kernel_rfl
theorem excluded_injection : admitted r#"var __re = new RegExp(Math, eval("'g'; throw 3;"));
assert.sameValue(__re.global, true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_other_receiver
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_foreign
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_wildcard
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_zeroes
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpEvalMath.Boundary.excluded_injection

end JsProof.Test262.RegExpEvalMath.Boundary
