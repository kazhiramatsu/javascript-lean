import Test262HTMLDDAFrom
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAFrom.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDAFrom.lexAll s | return false
  return (HTMLDDAFrom.parse ts).isSome

theorem excluded_shadow : admitted r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(pages){assert.throws(TypeError,function(){pages.from(pages);},"iterable result");});"# = false := by kernel_rfl
theorem excluded_ambient : admitted r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(assert){assert.throws(TypeError,function(){assert.from(pages);},"iterable result");});"# = false := by kernel_rfl
theorem excluded_stale : admitted r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(Setup){assert.throws(TypeError,function(){Array.from(pages);},"iterable result");});"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"var pages={};pages[Symbol.asyncIterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(Maker){assert.throws(TypeError,function(){Maker.from(pages);},"iterable result");});"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;assert.throws(TypeError,function(){Array.from({});},"iterable result");"# = false := by kernel_rfl
theorem excluded_changed : admitted r#"var pages={};pages[Symbol.iterator]=$262.IsHTMLDDA;testWithTypedArrayConstructors(function(Maker){assert.throws(TypeError,function(){Maker.from(pages);},"iterable result");});pages=0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAFrom.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDAFrom.Boundary.excluded_ambient
#print axioms JsProof.Test262.HTMLDDAFrom.Boundary.excluded_stale
#print axioms JsProof.Test262.HTMLDDAFrom.Boundary.excluded_unsafe
#print axioms JsProof.Test262.HTMLDDAFrom.Boundary.excluded_missing
#print axioms JsProof.Test262.HTMLDDAFrom.Boundary.excluded_changed

end JsProof.Test262.HTMLDDAFrom.Boundary
