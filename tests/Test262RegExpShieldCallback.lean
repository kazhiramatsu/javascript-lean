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

theorem callback_global : checked r#"assert(delete Function.prototype.apply);
for (let j = 0; j < 1; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xyy";
assert.sameValue(/x/[Symbol.replace](word, ""), "yy");
var fn = function() { return "Z"; };
assert.sameValue(/(y)/g[Symbol.replace](word, fn), "xZZ");"# = some true := by kernel_rfl

theorem callback_literal : checked r#"assert(delete String.prototype.charAt);
assert(delete String.prototype.charCodeAt);
assert(delete String.prototype.indexOf);
for (let j = 0; j < 1; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/(x)/[Symbol.replace](word, "$1$&"), "xxy");
var fn = function() { return "$&"; };
assert.sameValue(/(?<y>y)/[Symbol.replace](word, fn), "x$&");"# = some true := by kernel_rfl

theorem callback_absent : checked r#"assert(delete Array.prototype.concat);
for (let j = 0; j < 3; ++j) {
  Object.defineProperty(Array.prototype, j, {
    get: function() { throw new Test262Error(j + "g"); },
    set: function(item) { throw new Test262Error(j + "s"); },
  });
}
var word = "xy";
assert.sameValue(/q/[Symbol.replace](word, "$1$&"), "xy");
var fn = function() { return "Z"; };
assert.sameValue(/z/[Symbol.replace](word, fn), "xy");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpShield.Controls

#print axioms JsProof.Test262.RegExpShield.Controls.callback_global
#print axioms JsProof.Test262.RegExpShield.Controls.callback_literal
#print axioms JsProof.Test262.RegExpShield.Controls.callback_absent
