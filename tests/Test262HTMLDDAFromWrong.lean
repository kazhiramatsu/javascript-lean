import Test262HTMLDDAFrom
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAFrom.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAFrom.lexAll s | none
  let c ← HTMLDDAFrom.parse ts
  return HTMLDDAFrom.check c

theorem wrong_array : checked r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;assert.throws(RangeError,function(){Array.from(pages);},"iterable result");"# = some false := by kernel_rfl
theorem wrong_typed : checked r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(Make){assert.throws(RangeError,function(){Make.from(pages);},"iterable result");});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAFrom.Wrong.wrong_array
#print axioms JsProof.Test262.HTMLDDAFrom.Wrong.wrong_typed

end JsProof.Test262.HTMLDDAFrom.Wrong
