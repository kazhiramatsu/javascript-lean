import Test262FunctionBodyConversion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBodyConversion.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionBodyConversion.lexAll s | none
  let c ← FunctionBodyConversion.parse ts
  return FunctionBodyConversion.check c

theorem throw_text : checked r#"assertThrowsValue(() => Function("x",{toString(){throw 'body';}}),'body');"# = some true := by kernel_rfl
theorem bad_params : checked r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(){throw 7;}}),7);"# = some true := by kernel_rfl
theorem new_bound : checked r#"assertThrowsValue(() => new Function("/",{toString(){throw -0;}}),-0);"# = some true := by kernel_rfl
theorem undefined_value : checked r#"assertThrowsValue(() => Function({toString(){throw undefined;}}),undefined);"# = some true := by kernel_rfl
theorem false_value : checked r#"assertThrowsValue(() => Function("...z","x",{toString(){throw false;}}),false);"# = some true := by kernel_rfl
theorem null_value : checked r#"assertThrowsValue(() => new Function("***",{toString(){throw null;}}),null);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionBodyConversion.Ordinary.throw_text
#print axioms JsProof.Test262.FunctionBodyConversion.Ordinary.bad_params
#print axioms JsProof.Test262.FunctionBodyConversion.Ordinary.new_bound
#print axioms JsProof.Test262.FunctionBodyConversion.Ordinary.undefined_value
#print axioms JsProof.Test262.FunctionBodyConversion.Ordinary.false_value
#print axioms JsProof.Test262.FunctionBodyConversion.Ordinary.null_value

end JsProof.Test262.FunctionBodyConversion.Ordinary
