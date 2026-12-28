import Test262BoundMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundMetadata.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (BoundMetadata.parse ts).isSome

theorem excluded_split_number : admitted r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: 8 .75 }); assert.sameValue(convert.bind(null, 5).bind(false, 6).length, 6);"# = false := by kernel_rfl
theorem excluded_split_tail : admitted r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: 8. /* gap */ 75 }); assert.sameValue(convert.bind(null, 5).bind(false, 6).length, 6);"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"function convert(a,b,c){} Object.defineProperty(convert, 'name', { get: function(){throw
new Test262Error();} }); assert.throws(Test262Error, function(){ convert.bind(1); });"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"function convert(a,b,c){} Object.defineProperty(convert, 'name', { get: function(){throw new TypeError();} }); assert.throws(Test262Error, function(){ convert.bind(1); });"# = false := by kernel_rfl
theorem excluded_untracked : admitted r#"function convert(a,b,c){} assert.sameValue(convert.bind(...[]).length, 3);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function Number(a,b,c){} Object.defineProperty(Number, 'length', { value: 8.75 }); assert.sameValue(Number.bind(null, 5).bind(false, 6).length, 6);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"function convert(a,b,c){} verifyProperty(convert.bind(null, 5).bind(false, 6), 'length', { configurable:true, enumerable:false, writable:false, value:1,value:1, });"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { get: function(){throw new Test262Error();} }); assert.throws(Test262Error, function(){ convert.bind(1); });Object.defineProperty(convert, 'length', { value: 6 }); assert.sameValue(convert.bind().length, 6); convert();"# = false := by kernel_rfl

#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_split_number
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_split_tail
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_asi
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_getter
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_untracked
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_shadow
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_duplicate
#print axioms JsProof.Test262.BoundMetadata.Boundary.excluded_extra
end JsProof.Test262.BoundMetadata.Boundary
