import Test262RegExpSplitBorrowed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitBorrowed.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitBorrowed.lexAll s | none
  let c ← RegExpSplitBorrowed.parse ts
  return RegExpSplitBorrowed.check c

theorem dash : checked r#"var delimiter={flags:"",toString:()=>"-"};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,"H-k-M"),["H","k","M"]);"# = some true := by kernel_rfl
theorem empty_input : checked r#"var delimiter={flags:"",toString:()=>"r"};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,""),[""]);"# = some true := by kernel_rfl
theorem edges : checked r#"var delimiter={flags:"g",toString:()=>":"};assert.compareArray(RegExp.prototype[Symbol.split].call(delimiter,":d:"),["","d",""]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitBorrowed.Ordinary.dash
#print axioms JsProof.Test262.RegExpSplitBorrowed.Ordinary.empty_input
#print axioms JsProof.Test262.RegExpSplitBorrowed.Ordinary.edges

end JsProof.Test262.RegExpSplitBorrowed.Ordinary
