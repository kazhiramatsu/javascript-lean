import Test262RegExpShield
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpShield.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem plain_numbered : checked r#"assert(delete Array.prototype.concat);
for (let j = 0; j < 1; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/(x)/[Symbol.replace](word, "$1$&"), "xxy");
var fn = function() { return "Z"; };
assert.sameValue(/y/[Symbol.replace](word, fn), "xZ");"# = some true := by kernel_rfl

theorem plain_named : checked r#"assert(delete String.prototype.substring);
assert(delete String.prototype.slice);
for (let j = 0; j < 2; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/(?<one>x)/[Symbol.replace](word, "$<one>$<two>"), "xy");
var fn = function() { return "Z"; };
assert.sameValue(/y/[Symbol.replace](word, fn), "xZ");"# = some true := by kernel_rfl

theorem plain_holes : checked r#"assert(delete Array.prototype.push);
assert(delete Array.prototype[Symbol.iterator]);
for (let j = 0; j < 2; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/x/[Symbol.replace](word, "$3$03"), "$3$03y");
var fn = function() { return "Z"; };
assert.sameValue(/y/[Symbol.replace](word, fn), "xZ");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpShield.Controls

#print axioms JsProof.Test262.RegExpShield.Controls.plain_numbered
#print axioms JsProof.Test262.RegExpShield.Controls.plain_named
#print axioms JsProof.Test262.RegExpShield.Controls.plain_holes
