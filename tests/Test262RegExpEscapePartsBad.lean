import Test262RegExpEscapeParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpEscapeParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_forgotten : checked r#"const x='\udfff';
assert.sameValue(RegExp.escape(x),x);"# = some false := by kernel_rfl

theorem bad_order : checked r#"const y='\udc00\ud800';
assert.sameValue(RegExp.escape(y),'\\ud800\\udc00');"# = some false := by kernel_rfl

theorem bad_restart : checked r#"assert.sameValue(RegExp.escape('F'),'\\x46');
assert.sameValue(RegExp.escape('Z'),'Z');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpEscapeParts.Controls

#print axioms JsProof.Test262.RegExpEscapeParts.Controls.bad_forgotten
#print axioms JsProof.Test262.RegExpEscapeParts.Controls.bad_order
#print axioms JsProof.Test262.RegExpEscapeParts.Controls.bad_restart
