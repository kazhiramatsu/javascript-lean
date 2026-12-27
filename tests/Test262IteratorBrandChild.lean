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

theorem child_string : checked r#"var itr='two'[Symbol.iterator]();var child=Object.create(itr);assert.throws(TypeError,function(){child.next();});"# = some true := by kernel_rfl

theorem child_box : checked r#"var itr=new String()[Symbol.iterator]();var child=Object.create(itr);assert.throws(TypeError,function(){child.next();});"# = some true := by kernel_rfl

theorem child_regexp : checked r#"var itr=/./[Symbol.matchAll]('b');var child=Object.create(itr);assert.throws(TypeError,function(){child.next();});"# = some true := by kernel_rfl

end JsProof.Test262.IteratorBrand.Controls

#print axioms JsProof.Test262.IteratorBrand.Controls.child_string
#print axioms JsProof.Test262.IteratorBrand.Controls.child_box
#print axioms JsProof.Test262.IteratorBrand.Controls.child_regexp
