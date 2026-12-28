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

theorem units_transfer : checked r#"const lead='\uD801\uD802';
const tail=lead;
assert.sameValue(RegExp.escape(tail),'\\ud801\\ud802');"# = some true := by kernel_rfl

theorem units_newline : checked r#"const s='λ';
assert.sameValue(RegExp.escape(s),s);"# = some true := by kernel_rfl

theorem units_initial : checked r#"assert.sameValue(RegExp.escape('7-8'),'\\x37\\x2d8');
assert.sameValue(RegExp.escape('X-x'),'\\x58\\x2dx');"# = some true := by kernel_rfl

theorem units_pair : checked r#"const s=String.fromCharCode(0xD808,0xDD00);
assert.sameValue(RegExp.escape(s),s);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpEscapeParts.Controls

#print axioms JsProof.Test262.RegExpEscapeParts.Controls.units_transfer
#print axioms JsProof.Test262.RegExpEscapeParts.Controls.units_newline
#print axioms JsProof.Test262.RegExpEscapeParts.Controls.units_initial
#print axioms JsProof.Test262.RegExpEscapeParts.Controls.units_pair
