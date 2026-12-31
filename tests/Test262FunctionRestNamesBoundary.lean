import Test262FunctionRestNames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionRestNames.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionRestNames.lexAll s | return false
  return (FunctionRestNames.parse ts).isSome

theorem excluded_strict : admitted r#""use strict";var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"var f2 = (...let)
=> let + 7; assert.sameValue(f2(3,5), "3,57");"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"function g3(x, ...eval) { return/*
*/ eval + x; } assert.sameValue(g3(10,3,7), "3,710");"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var f2 = (...let,) => let + 7; assert.sameValue(f2(3,5), "3,57");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function g3(x, ...x) { return eval + x; } assert.sameValue(g3(10,3,7), "3,710");"# = false := by kernel_rfl
theorem excluded_wrong_name : admitted r#"function g3(x, ...eval) { return yield + x; } assert.sameValue(g3(10,3,7), "3,710");"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f3(3,5), "3,57");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");"# = false := by kernel_rfl
theorem excluded_early : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");function h() { "use sloppy"; var badNames = ["eval"]; for (var badName of ["let","yield"]) { assert.throws(SyntaxError, () => eval(`var q = (...${badName}) => ${badName} + 42;`)); assert.throws(SyntaxError, () => eval(`function r(x, ...${badName}) { return x + ${badName}; }`)); } } h();"# = false := by kernel_rfl
theorem excluded_typo : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");function h() { "use strict"; var badNames = ["eval"]; for (var badName of ["let","yield"]) { assert.throws(SyntaxError, () => eval(`var q = (...${badNames}) => ${badName} + 42;`)); assert.throws(SyntaxError, () => eval(`function r(x, ...${badName}) { return x + ${badName}; }`)); } } h();"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");function h() { "use strict"; var badNames = ["eval"]; for (var badName of ["let","yield"]) { assert.throws(SyntaxError, () => (0,eval)(`var q = (...${badName}) => ${badName} + 42;`)); assert.throws(SyntaxError, () => eval(`function r(x, ...${badName}) { return x + ${badName}; }`)); } } h();"# = false := by kernel_rfl
theorem excluded_cast : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");function h() { "use strict"; var badNames = ["eval"]; for (var badName of ["let","yield"]) { assert.throws(TypeError, () => eval(`var q = (...${badName}) => ${badName} + 42;`)); assert.throws(SyntaxError, () => eval(`function r(x, ...${badName}) { return x + ${badName}; }`)); } } h();"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");function h() { "use strict"; var badNames = ["eval"]; for (var badName of ["let","yield"]) { assert.throws(SyntaxError, () => eval(`var q = (...${badName}) => ${badName} + eval();`)); assert.throws(SyntaxError, () => eval(`function r(x, ...${badName}) { return x + ${badName}; }`)); } } h();"# = false := by kernel_rfl
theorem excluded_stray : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");f1();"# = false := by kernel_rfl
theorem excluded_marker : admitted r#"var f2 = (...let) => let + 7; assert.sameValue(f2(3,5), "3,57");function h() { "use strict"; var badNames = ["eval"]; for (var badName of ["let","yield"]) { assert.throws(SyntaxError, () => eval('#arrowTemplate')); assert.throws(SyntaxError, () => eval(`function r(x, ...${badName}) { return x + ${badName}; }`)); } } h();"# = false := by kernel_rfl
theorem excluded_number : admitted r#"var f2 = (...let) => let + 9007199254740992; assert.sameValue(f2(3,5), "3,57");"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_strict
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_return_line
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_trailing
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_duplicate
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_early
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_typo
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_indirect
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_cast
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_dynamic
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_stray
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_marker
#print axioms JsProof.Test262.FunctionRestNames.Boundary.excluded_number

end JsProof.Test262.FunctionRestNames.Boundary
