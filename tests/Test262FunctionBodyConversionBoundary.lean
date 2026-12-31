import Test262FunctionBodyConversion
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionBodyConversion.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionBodyConversion.lexAll s | return false
  return (FunctionBodyConversion.parse ts).isSome

theorem excluded_arrow : admitted r#"assertThrowsValue(()
=> Function("(bad","unclosed)",{toString(){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(){throw/*
*/7;}}),7);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{valueOf(){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_return_value : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(){return 7;}}),7);"# = false := by kernel_rfl
theorem excluded_numeric : admitted r#"assertThrowsValue(() => Function(9,"unclosed)",{toString(){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_method : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(v){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_symbol : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{[Symbol.toPrimitive](){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_call : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(){throw f();}}),7);"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"assertThrowsValue(() => Function("\x40","unclosed)",{toString(){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(){throw 7;}}),7);0;"# = false := by kernel_rfl
theorem excluded_many : admitted r#"assertThrowsValue(() => Function("p","p","p","p","p","p","p","p","p","p","p","p","p",{toString(){throw 7;}}),7);"# = false := by kernel_rfl
theorem excluded_object : admitted r#"assertThrowsValue(() => Function("(bad","unclosed)",{toString(){throw {};}}),7);"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_arrow
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_restricted
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_missing
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_return_value
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_numeric
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_method
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_symbol
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_call
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_escape
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_many
#print axioms JsProof.Test262.FunctionBodyConversion.Boundary.excluded_object

end JsProof.Test262.FunctionBodyConversion.Boundary
