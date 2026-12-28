import Test262RegExpSeparatorObject
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSeparatorObject.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_fresh : checked r#"var piece = { toString: function() { return /2/; } }; Number.prototype.split = String.prototype.split; try { var result = (2).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert.sameValue(err instanceof TypeError, false); }"# = some false := by kernel_rfl

theorem wrong_regexp : checked r#"var piece = { toString: function() { return /1/; } }; Number.prototype.split = String.prototype.split; try { var result = (11).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof RegExp, 'catch'); }"# = some false := by kernel_rfl

theorem wrong_caught : checked r#"var piece = { toString: function() { throw /0/; } }; Number.prototype.split = String.prototype.split; try { var result = (90.4).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }"# = some false := by kernel_rfl

theorem wrong_primitive : checked r#"var piece = { toString: function() { throw /8/; } }; Number.prototype.split = String.prototype.split; try { var result = (0).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert.sameValue(err instanceof RegExp, false); }"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSeparatorObject.Controls

#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.wrong_fresh
#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.wrong_regexp
#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.wrong_caught
#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.wrong_primitive
