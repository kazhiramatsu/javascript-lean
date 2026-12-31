import Test262FunctionNameMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameMethod.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNameMethod.lexAll s | return false
  return (FunctionNameMethod.parse ts).isSome

theorem excluded_declaration : admitted r#"function testMethod(prefix){}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();function testMethod(prefix,eval,prototype=false){}"# = false := by kernel_rfl
theorem excluded_asynchronous : admitted r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();async function testMethod(prefix,classPrefix='',prototype=false){}"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_declaration
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_asynchronous

private def shape (s : String) := Id.run do
  let some ts := scan (FunctionMetadata.ascii s) | return false
  let some ts := FunctionHeritage.take [.lp,headerSlot,.lc] ts | return false
  return (each [.prop] ts).isSome
theorem separated :
    shape "(${classPrefix}{${prefix} prop(${param}){}${sep}})" = true := by kernel_rfl
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.separated
private def called (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => (invocations 1 ts).isSome

theorem excluded_no_space :
    shape "(${classPrefix}{${prefix}prop(${param}){}${sep}})" = false := by kernel_rfl

theorem excluded_newline :
    shape "(${classPrefix}{${prefix} \nprop(${param}){}${sep}})" = false := by kernel_rfl

theorem excluded_code : called "testMethod('static async ()=>{}','class');" = false := by kernel_rfl
theorem excluded_wrong_site : called "testMethod('get','class');" = false := by kernel_rfl
theorem excluded_static_object : called "testMethod('static');" = false := by kernel_rfl
theorem excluded_proto : called "testMethod('static *','class',true);" = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_no_space
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_newline
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_code
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_wrong_site
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_static_object
#print axioms JsProof.Test262.FunctionNameMethod.Boundary.excluded_proto

end JsProof.Test262.FunctionNameMethod.Boundary
