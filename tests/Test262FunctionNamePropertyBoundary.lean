import Test262FunctionNameProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameProperty.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNameProperty.lexAll s | return false
  return (FunctionNameProperty.parse ts).isSome

theorem excluded_wildcard : admitted r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();var exprs=[['class {get x(){}}',false],];"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"var fooSymbol=Symbol('\x66oo');"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var fooSymbol=Symbol('foo');alert();"# = false := by kernel_rfl
theorem excluded_spaced_re : admitted r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();var exprs=[['()=>{}',false],];function testPropertyDefinition(expr,named){var obj=eval(`({[/b/]: ${expr},})`);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameProperty.Boundary.excluded_wildcard
#print axioms JsProof.Test262.FunctionNameProperty.Boundary.excluded_escape
#print axioms JsProof.Test262.FunctionNameProperty.Boundary.excluded_extra
#print axioms JsProof.Test262.FunctionNameProperty.Boundary.excluded_spaced_re

end JsProof.Test262.FunctionNameProperty.Boundary
