import Test262FunctionInstance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionInstance.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionInstance.lexAll s | return false
  return (FunctionInstance.parse ts).isSome

theorem excluded_matching_name : admitted r#"var fetch=Object.getOwnPropertyDescriptor({get item(){}},'other').get; "# = false := by kernel_rfl
theorem excluded_line_break : admitted r#"var view=new Proxy({}, {getPrototypeOf:function(){throw
new Test262Error();}}); "# = false := by kernel_rfl
theorem excluded_extra_getter : admitted r#"var fetch=Object.getOwnPropertyDescriptor({get item(){return 2;}},'item').get; "# = false := by kernel_rfl
theorem excluded_different_symbol : admitted r#"var Maker=function(){}; assert.sameValue(Maker[Symbol.match]({}),false);"# = false := by kernel_rfl
theorem excluded_repeated_binding : admitted r#"var Maker=function(){}; var Maker=function(){}; "# = false := by kernel_rfl
theorem excluded_reserved_binding : admitted r#"var Symbol=function(){}; "# = false := by kernel_rfl
theorem excluded_anonymous_statement : admitted r#"assert.throws(TypeError,function(){function(){}[Symbol.hasInstance]({});});"# = false := by kernel_rfl
theorem excluded_extra_trap : admitted r#"var view=new Proxy({}, {get:function(){throw new Test262Error();}}); "# = false := by kernel_rfl
theorem excluded_trailing_code : admitted r#"var Maker=function(){}; assert.sameValue(Maker[Symbol.hasInstance](false),false); effect();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_matching_name
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_line_break
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_extra_getter
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_different_symbol
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_repeated_binding
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_reserved_binding
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_anonymous_statement
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_extra_trap
#print axioms JsProof.Test262.FunctionInstance.Boundary.excluded_trailing_code

end JsProof.Test262.FunctionInstance.Boundary
