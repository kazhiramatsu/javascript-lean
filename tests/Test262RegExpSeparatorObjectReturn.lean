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

theorem return_plain : checked r#"var piece = { toString: function() { return /4/g; } }; Number.prototype.split = String.prototype.split; try { var result = (4.5).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert(err instanceof TypeError, 'catch'); }"# = some true := by kernel_rfl

theorem return_inherited : checked r#"var piece = { toString: function() { return /7/; } }; Number.prototype.split = String.prototype.split; try { var result = (-0).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert.sameValue(err instanceof RegExp, false); }"# = some true := by kernel_rfl

theorem return_long : checked r#"var piece = { toString: function() { return /\u0039/g; } }; Number.prototype.split = String.prototype.split; try { var result = (13.100000000000000000000123).split(piece); Test262Error.thrower('unexpected normal return'); } catch (err) { assert.sameValue(err instanceof TypeError, true); }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSeparatorObject.Controls

#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.return_plain
#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.return_inherited
#print axioms JsProof.Test262.RegExpSeparatorObject.Controls.return_long
