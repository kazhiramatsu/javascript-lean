import Test262StringGetter
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringGetter.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem paths_exotic : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return function(){return 'Y  ';};},get toString(){text += 1;return function(){return 'Y  ';};},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)
assert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,0);assert.sameValue(fallback,0);"# = some true := by kernel_rfl

theorem paths_first : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return function(){return 'Y  ';};},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)
assert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,0);"# = some true := by kernel_rfl

theorem paths_second : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)
assert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);"# = some true := by kernel_rfl

theorem paths_bad_exotic : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return function(){return 'Y  ';};},get toString(){text += 1;return function(){return 'Y  ';};},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)
assert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,0);"# = some false := by kernel_rfl

theorem paths_bad_skip : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return function(){return 'Y  ';};},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)
assert.sameValue(exotic,0);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,0);"# = some false := by kernel_rfl

theorem paths_bad_return : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimStart.call(box)
assert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);"# = some false := by kernel_rfl

theorem paths_bad_last : checked r#"var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)
assert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,0);"# = some false := by kernel_rfl

end JsProof.Test262.StringGetter.Controls

#print axioms JsProof.Test262.StringGetter.Controls.paths_exotic
#print axioms JsProof.Test262.StringGetter.Controls.paths_first
#print axioms JsProof.Test262.StringGetter.Controls.paths_second
#print axioms JsProof.Test262.StringGetter.Controls.paths_bad_exotic
#print axioms JsProof.Test262.StringGetter.Controls.paths_bad_skip
#print axioms JsProof.Test262.StringGetter.Controls.paths_bad_return
#print axioms JsProof.Test262.StringGetter.Controls.paths_bad_last
