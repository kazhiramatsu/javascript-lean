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

theorem throw_same : checked r#"var piece = { toString: function() { throw /2/; } }; Number.prototype.split = String.prototype.split; try { var result = (23).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof RegExp, 'catch'); }"# = some true := by kernel_rfl

theorem throw_other : checked r#"var piece = { toString: function() { throw /9/; } }; Number.prototype.split = String.prototype.split; try { var result = (90.11).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert.sameValue(err instanceof TypeError, false); }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSeparatorObject.Controls

#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.throw_same
#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.throw_other
