import Test262RegExpSplitBorrowed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitBorrowed.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSplitBorrowed.lexAll s | return false
  return (RegExpSplitBorrowed.parse ts).isSome

theorem excluded_shadow : admitted r#"var RegExp={flags:"",toString:()=>","};assert.compareArray(RegExp.prototype[Symbol.split].call(RegExp,"q,r"),["q","r"]);"# = false := by kernel_rfl
theorem excluded_identity : admitted r#"var delimiter={flags:"",toString:()=>","};assert.compareArray(RegExp.prototype[Symbol.split].call({},"q,r"),["q","r"]);"# = false := by kernel_rfl
theorem excluded_regexp : admitted r#"var delimiter={flags:"",toString:()=>"."};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"q,r"),["q","r"]);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var delimiter={flags:"",get toString:()=>","};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"q,r"),["q","r"]);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var delimiter={flags:"",toString:()=>","};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"q,r"),["q","r"]);void 0;"# = false := by kernel_rfl
theorem excluded_mode : admitted r#"var delimiter={flags:"i",toString:()=>","};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"q,r"),["q","r"]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitBorrowed.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitBorrowed.Boundary.excluded_identity
#print axioms JsProof.Test262.RegExpSplitBorrowed.Boundary.excluded_regexp
#print axioms JsProof.Test262.RegExpSplitBorrowed.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpSplitBorrowed.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpSplitBorrowed.Boundary.excluded_mode

end JsProof.Test262.RegExpSplitBorrowed.Boundary
