import Test262RegExpSplitBorrowed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitBorrowed.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitBorrowed.lexAll s | none
  let c ← RegExpSplitBorrowed.parse ts
  return RegExpSplitBorrowed.check c

theorem wrong_count : checked r#"var delimiter={flags:"",toString:()=>"_"};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"9_1"),["9_1"]);"# = some false := by kernel_rfl
theorem lost_edge : checked r#"var delimiter={flags:"",toString:()=>"x"};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"x"),[""]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitBorrowed.Wrong.wrong_count
#print axioms JsProof.Test262.RegExpSplitBorrowed.Wrong.lost_edge

end JsProof.Test262.RegExpSplitBorrowed.Wrong
