import Test262HTMLDDAFrom
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAFrom.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAFrom.lexAll s | none
  let c ← HTMLDDAFrom.parse ts
  return HTMLDDAFrom.check c

theorem unboxed : checked r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;assert.throws(TypeError,function(){Array.from(pages);},"iterable result");"# = some true := by kernel_rfl
theorem ten_ctors : checked r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(TypedArray){assert.throws(TypeError,function(){TypedArray.from(pages);},"iterable result");});"# = some true := by kernel_rfl
theorem renamed : checked r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(Maker){assert.throws(TypeError,function(){Maker.from(pages);},"iterable result");});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAFrom.Ordinary.unboxed
#print axioms JsProof.Test262.HTMLDDAFrom.Ordinary.ten_ctors
#print axioms JsProof.Test262.HTMLDDAFrom.Ordinary.renamed

end JsProof.Test262.HTMLDDAFrom.Ordinary
