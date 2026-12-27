import Test262IteratorBrand
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IteratorBrand.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem call_primitives : checked r#"var proto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));var recv;var call=function(){proto.next.call(recv);};recv=42;assert.throws(TypeError,call,'brand');recv='ab';assert.throws(TypeError,call,'brand');recv=Symbol();assert.throws(TypeError,call,'brand');recv=null;assert.throws(TypeError,call,'brand');"# = some true := by kernel_rfl

theorem call_text : checked r#"var proto=Object.getPrototypeOf('a'[Symbol.iterator]());var recv;var call=function(){proto.next.call(recv);};recv=42;assert.throws(TypeError,call,'brand');recv='ab';assert.throws(TypeError,call,'brand');recv=Symbol();assert.throws(TypeError,call,'brand');recv=null;assert.throws(TypeError,call,'brand');"# = some true := by kernel_rfl

end JsProof.Test262.IteratorBrand.Controls

#print axioms JsProof.Test262.IteratorBrand.Controls.call_primitives
#print axioms JsProof.Test262.IteratorBrand.Controls.call_text
