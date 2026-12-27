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

theorem bad_child : checked r#"var itr='two'[Symbol.iterator]();var child=Object.create(itr);assert.throws(Test262Error,function(){child.next();});"# = some false := by kernel_rfl

theorem bad_borrow : checked r#"var proto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));var recv;var call=function(){proto.next.call(recv);};recv=42;assert.throws(Test262Error,call,'brand');recv='ab';assert.throws(TypeError,call,'brand');recv=Symbol();assert.throws(TypeError,call,'brand');recv=null;assert.throws(TypeError,call,'brand');"# = some false := by kernel_rfl

end JsProof.Test262.IteratorBrand.Controls

#print axioms JsProof.Test262.IteratorBrand.Controls.bad_child
#print axioms JsProof.Test262.IteratorBrand.Controls.bad_borrow
