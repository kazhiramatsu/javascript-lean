import Test262FunctionBodyConversion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBodyConversion.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBodyConversion.lexAll s | none
  let c ← FunctionBodyConversion.parse ts
  return FunctionBodyConversion.check c

theorem wrong_zero : checked r#"assertThrowsValue(() => Function({toString(){throw -0;}}),0);"# = some false := by kernel_rfl
theorem wrong_type : checked r#"assertThrowsValue(() => Function("x",{toString(){throw 3;}}),'3');"# = some false := by kernel_rfl
theorem wrong_text : checked r#"assertThrowsValue(() => Function("x","x",{toString(){throw 'x';}}),'y');"# = some false := by kernel_rfl
theorem wrong_new : checked r#"assertThrowsValue(() => new Function("%",{toString(){throw null;}}),undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBodyConversion.Wrong.wrong_zero
#print axioms JsProof.Test262.FunctionBodyConversion.Wrong.wrong_type
#print axioms JsProof.Test262.FunctionBodyConversion.Wrong.wrong_text
#print axioms JsProof.Test262.FunctionBodyConversion.Wrong.wrong_new

end JsProof.Test262.FunctionBodyConversion.Wrong
