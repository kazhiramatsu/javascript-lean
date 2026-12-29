import Test262PrototypeObservation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeObservation.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (PrototypeObservation.parse ts).isSome

theorem excluded_function_arity : admitted r#"var f=function(a){}; Object.defineProperty(Function.prototype,'note',{value:1}); var g=f.bind({}); assert(true);"# = false := by kernel_rfl
theorem excluded_call : admitted r#"var f=function(){}; Object.defineProperty(Function.prototype,'note',{value:1}); f(); assert(true);"# = false := by kernel_rfl
theorem excluded_handler : admitted r#"Object.defineProperty(Function.prototype,'bind',{value:1}); assert(true);"# = false := by kernel_rfl
theorem excluded_regexp : admitted r#"Object.defineProperty(RegExp.prototype,'source',{value:1}); assert(true);"# = false := by kernel_rfl
theorem excluded_namespace : admitted r#"var JSON=false; Object.defineProperty(Object.prototype,'note',{value:5}); assert(true);"# = false := by kernel_rfl
theorem excluded_private_alias : admitted r#"var InternalJSONRef=false; Object.defineProperty(Object.prototype,'note',{value:1}); assert(true);"# = false := by kernel_rfl
theorem excluded_copy : admitted r#"Object.defineProperty(Object.prototype,'note',{value:7}); var x=JSON; assert(true);"# = false := by kernel_rfl
theorem excluded_flag_rebind : admitted r#"var seen=false; Object.defineProperty(Object.prototype,'note',{value:true}); for(var k in Math){if(k==='note'){seen=true;}} assert.sameValue(k,'note');"# = false := by kernel_rfl
theorem excluded_outer : admitted r#"var x=false; Object.defineProperty(Boolean.prototype,'note',{value:7}); var y=x.bind({}); assert(true);"# = false := by kernel_rfl
theorem excluded_unexpected_argument : admitted r#"var f=function(){}; Object.defineProperty(Function.prototype,'note',{value:7}); var y=f.bind({},13); assert(true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_function_arity
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_call
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_handler
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_regexp
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_namespace
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_private_alias
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_copy
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_flag_rebind
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_outer
#print axioms JsProof.Test262.PrototypeObservation.Boundary.excluded_unexpected_argument
end JsProof.Test262.PrototypeObservation.Boundary
