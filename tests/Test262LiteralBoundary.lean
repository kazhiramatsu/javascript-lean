import Test262Literal
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.LiteralScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_parent : accepted "Object.defineProperty(other.prototype,\"0\",{value:19,writable:false,configurable:true});var a=[27];assert.sameValue(a[0],27);assert.sameValue(a.hasOwnProperty(\"0\"),true);assert.sameValue(Array.prototype[0],19);" = false := by kernel_rfl

theorem wrong_flags : accepted "Object.defineProperty(Array.prototype,\"0\",{value:19,writable:true,configurable:true});var a=[27];assert.sameValue(a[0],27);assert.sameValue(a.hasOwnProperty(\"0\"),true);assert.sameValue(Array.prototype[0],19);" = false := by kernel_rfl

theorem non_index : accepted "Object.defineProperty(Array.prototype,\"00\",{value:19,writable:false,configurable:true});var a=[27];assert.sameValue(a[0],27);assert.sameValue(a.hasOwnProperty(\"0\"),true);assert.sameValue(Array.prototype[0],19);" = false := by kernel_rfl

theorem index_overflow : accepted "Object.defineProperty(Array.prototype,\"4294967295\",{value:19,writable:false,configurable:true});var a=[27];assert.sameValue(a[0],27);assert.sameValue(a.hasOwnProperty(\"0\"),true);assert.sameValue(Array.prototype[0],19);" = false := by kernel_rfl

theorem different_key : accepted "var a=[1];assert.sameValue(a.__proto__,Array.prototype);" = false := by kernel_rfl

theorem smashed_guard : accepted "var a=[-0];if(a[0]! ==0){throw new Test262Error(\"bad\");}" = false := by kernel_rfl

theorem unsafe_throw : accepted "var a=[-0];if(a[0]!==0){throw\nnew Test262Error(\"bad\");}" = false := by kernel_rfl

theorem fallthrough : accepted "var a=[-0];if(a[0]!==0){x();throw new Test262Error(\"bad\");}" = false := by kernel_rfl

theorem call : accepted "var a=[f()];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem read_while_constructing : accepted "var a=[a];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem omitted_separator : accepted "var a=[[1] [2]];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem method_override : accepted "Array.prototype.toString=0;var a=[1];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem method_call : accepted "var a=[1];assert.sameValue(a.toString(),\"1\");" = false := by kernel_rfl

theorem extra_after : accepted "var a=[1];assert.sameValue(a.length,1);a.push(2);" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert=[];var a=[1];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem shadow_array : accepted "var Array=[];var a=[1];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem unknown_alias : accepted "var a=other[0];assert.sameValue(a.length,1);" = false := by kernel_rfl

theorem computed_name : accepted "var a=[1];assert.sameValue(a[\"0\"],1);" = false := by kernel_rfl

end JsProof.Test262.LiteralScripts.Boundary

#print axioms JsProof.Test262.LiteralScripts.Boundary.wrong_parent
#print axioms JsProof.Test262.LiteralScripts.Boundary.wrong_flags
#print axioms JsProof.Test262.LiteralScripts.Boundary.non_index
#print axioms JsProof.Test262.LiteralScripts.Boundary.index_overflow
#print axioms JsProof.Test262.LiteralScripts.Boundary.different_key
#print axioms JsProof.Test262.LiteralScripts.Boundary.smashed_guard
#print axioms JsProof.Test262.LiteralScripts.Boundary.unsafe_throw
#print axioms JsProof.Test262.LiteralScripts.Boundary.fallthrough
#print axioms JsProof.Test262.LiteralScripts.Boundary.call
#print axioms JsProof.Test262.LiteralScripts.Boundary.read_while_constructing
#print axioms JsProof.Test262.LiteralScripts.Boundary.omitted_separator
#print axioms JsProof.Test262.LiteralScripts.Boundary.method_override
#print axioms JsProof.Test262.LiteralScripts.Boundary.method_call
#print axioms JsProof.Test262.LiteralScripts.Boundary.extra_after
#print axioms JsProof.Test262.LiteralScripts.Boundary.shadow_assert
#print axioms JsProof.Test262.LiteralScripts.Boundary.shadow_array
#print axioms JsProof.Test262.LiteralScripts.Boundary.unknown_alias
#print axioms JsProof.Test262.LiteralScripts.Boundary.computed_name
