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

theorem bad_digits : checked r#"assert(delete Array.prototype.concat);
for (let j = 0; j < 1; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/(x)/[Symbol.replace](word, "$1$&"), "xy");
var fn = function() { return "Z"; };
assert.sameValue(/y/[Symbol.replace](word, fn), "xZ");"# = some false := by kernel_rfl

theorem bad_expand : checked r#"assert(delete Array.prototype.concat);
for (let j = 0; j < 1; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/(x)/[Symbol.replace](word, "$1$&"), "xxy");
var fn = function() { return "$&"; };
assert.sameValue(/y/[Symbol.replace](word, fn), "xy");"# = some false := by kernel_rfl

theorem bad_calls : checked r#"assert(delete Array.prototype.concat);
for (let j = 0; j < 1; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/(x)/[Symbol.replace](word, "$1$&"), "xxy");
var fn = function() { return "Z"; };
assert.sameValue(/x/[Symbol.replace](word, fn), "xy");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpShield.Controls

#print axioms JsProof.Test262.RegExpShield.Controls.bad_digits
#print axioms JsProof.Test262.RegExpShield.Controls.bad_expand
#print axioms JsProof.Test262.RegExpShield.Controls.bad_calls
