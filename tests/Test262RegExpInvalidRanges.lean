import Test262RegExpInvalid
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpInvalid.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem ranges_inverted : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[z-a]"); });"# = some true := by kernel_rfl

theorem ranges_after_pair : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("[0-8w-e]").exec("a"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some true := by kernel_rfl

theorem ranges_after_escape : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("[\\x230k-B]").exec(""))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some true := by kernel_rfl

theorem ranges_after_control : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[\\c4s-q]"); });"# = some true := by kernel_rfl

theorem ranges_after_octal : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[\\11z-m]"); });"# = some true := by kernel_rfl

theorem ranges_at_start : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("^[^t-cq-a]$"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpInvalid.Controls

#print axioms JsProof.Test262.RegExpInvalid.Controls.ranges_inverted
#print axioms JsProof.Test262.RegExpInvalid.Controls.ranges_after_pair
#print axioms JsProof.Test262.RegExpInvalid.Controls.ranges_after_escape
#print axioms JsProof.Test262.RegExpInvalid.Controls.ranges_after_control
#print axioms JsProof.Test262.RegExpInvalid.Controls.ranges_after_octal
#print axioms JsProof.Test262.RegExpInvalid.Controls.ranges_at_start
