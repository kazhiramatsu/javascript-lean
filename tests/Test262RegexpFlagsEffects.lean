import Test262RegexpFlags
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlags.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effects_order : checked r#"var seen="";var receiver={get sticky(){seen+="Z";},get unicodeSets(){seen+="V";},get global(){seen+="A";},};var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;get.call(receiver);assert.sameValue(seen,"AVZ");"# = some true := by kernel_rfl

theorem effects_empty : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;assert.sameValue(get.call({get multiline(){throw new Test262Error();}}),"");"# = some false := by kernel_rfl

theorem effects_throw : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;assert.throws(Test262Error,function(){get.call({get unicodeSets(){throw new Test262Error();},});});"# = some true := by kernel_rfl

theorem effects_primitives : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;assert.throws(TypeError,function(){get.call(3n);});assert.throws(TypeError,function(){get.call(Symbol());});"# = some true := by kernel_rfl

theorem effects_class : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;assert.throws(TypeError,function(){get.call({get unicodeSets(){throw new Test262Error();},});});"# = some false := by kernel_rfl

theorem effects_order_bad : checked r#"var seen="";var receiver={get sticky(){seen+="Z";},get unicodeSets(){seen+="V";},get global(){seen+="A";},};var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;get.call(receiver);assert.sameValue(seen,"AZV");"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlags.Controls

#print axioms JsProof.Test262.RegexpFlags.Controls.effects_order
#print axioms JsProof.Test262.RegexpFlags.Controls.effects_empty
#print axioms JsProof.Test262.RegexpFlags.Controls.effects_throw
#print axioms JsProof.Test262.RegexpFlags.Controls.effects_primitives
#print axioms JsProof.Test262.RegexpFlags.Controls.effects_class
#print axioms JsProof.Test262.RegexpFlags.Controls.effects_order_bad
